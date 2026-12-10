import copy
import re
import unittest
import importlib.resources as res

import kurt.kurt as kurt

# Regression test for a real class of bug found auditing the `local`/selective-export
# feature (doc/kurt-soundness.md #7): a symbol can have full syntax declared (`infix`,
# `prefix`, `postfix`) in a shipped theory, but if no *exported* (labelled, non-`local`) fact
# in that same file ever mentions it, its syntax is silently dropped when the theory is
# `load`ed -- even though the file's own source clearly intends the symbol to be usable
# (declaring `infix ^ 75 75` is not an accident). Found two real casualties this way: `^` in
# number.kurt and `invimplies` in propositional.kurt, both fixed by adding a genuine axiom that
# mentions the symbol. This test declares every `infix`/`prefix`/`postfix` symbol found in
# each shipped theory's own source text and asserts each one survived that file's `load`, so
# a future edit can't reintroduce this silently.

# every shipped theory (a list of ten missed the nine added later: divisibility, field, ...)
THEORIES = sorted(p.name[:-len('.kurt')] for p in res.files('kurt.theories').iterdir()
                  if p.name.endswith('.kurt') and p.name != 'minimal.kurt')   # (the core, not loadable)

# genuinely, deliberately unaxiomatized syntax: none since 2026-12-04 (set.kurt's `:` was only an alias of `in`;
# now it is a part of the mixfix `_:_→_`, checked below)
KNOWN_UNAXIOMATIZED: dict[str, set[str]] = {}

def declared_operators(theory: str) -> set[str]:
    path = res.files('kurt.theories').joinpath(f'{theory}.kurt')
    text = path.read_text()
    declared = set()
    for line in text.splitlines():
        line = line.split(';', 1)[0].strip()   # drop comments
        for kw in ('infix', 'prefix', 'postfix', 'brackets'):
            if line.startswith(kw + ' '):
                rest = line[len(kw):]
                for tok in re.split(r'[,\s]+', rest.strip()):
                    if tok and not tok.lstrip('-').isdigit():
                        declared.add(tok.strip('"'))
    return declared

class TestTheorySyntaxSurvivesLoad(unittest.TestCase):
    def test_every_declared_operator_survives_its_own_load(self):
        self.assertIn('vectorspace', THEORIES)
        for theory in THEORIES:
            with self.subTest(theory=theory):
                kb = copy.deepcopy(kurt.initial_kb)
                kb = kurt.load_file(f'{theory}.kurt', kb, main=False)
                exempt = KNOWN_UNAXIOMATIZED.get(theory, set())
                for op in declared_operators(theory) - exempt:
                    self.assertTrue(
                        kb.is_infix(op) or kb.is_prefix(op) or kb.is_postfix(op) or kb.is_bracket(op),
                        f"`{op}` is declared as syntax in {theory}.kurt but doesn't survive "
                        f"`load {theory}` -- no exported fact in the file mentions it, so its "
                        f"syntax is silently dropped (see doc/kurt-soundness.md #7)."
                    )

    def test_a_mixfix_shape_survives_its_load(self):
        # set.kurt's `_:_→_` is read away by its `inline` (no fact mentions it): its shape and its fixed tokens are exported
        kb = kurt.load_file('set.kurt', copy.deepcopy(kurt.initial_kb), main=False)
        self.assertIsNotNone(kb.get_mixfix('_:_to_'))
        result = kurt.check_text('load set\nconst f, A, B\nuse f : A → B\nf ∈ map A B\n')
        self.assertTrue(result.ok, result.error)

    def test_a_mixfix_shape_is_listed_as_written(self):
        # `syntax` and `notation` show a mixfix declaration as the theory wrote it (`→`, not the canonical
        # `to`), with its powers and where it is declared; `syntax :`, `syntax →` find it by one of its fixed tokens (todo 73,
        # step 4: no `mixfix` keyword, `notation` alone lists every notation)
        result = kurt.check_text('load set\nsyntax :\nsyntax →\nnotation\nnotation if_then_else_ 5\nnotation\nsyntax\n')
        self.assertTrue(result.ok, result.error)
        lines = [line for line in result.output.splitlines() if 'notation _:_' in line]
        self.assertEqual(len(lines), 5, result.output)          # (syntax :, syntax →, notation, notation, syntax)
        for line in lines:
            self.assertRegex(line, r'^notation _:_→_ 25 25 +; level 1, set\.kurt:\d+$')
        self.assertEqual(len([line for line in result.output.splitlines() if line.startswith('notation if_then_else_ 5')]), 2, result.output)
        self.assertNotIn('_:_to_', result.output)

if __name__ == '__main__':
    unittest.main()
