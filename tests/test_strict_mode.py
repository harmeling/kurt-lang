import copy
import os
import tempfile
import unittest

import kurt.kurt as kurt   # the module itself, since `strict_mode` is a module-level setting


# `--strict` (for grading): `use`, `todo`, `chain` and `calc` bindings are only allowed in trusted theory files,
# i.e. the theories that come with Kurt, or the ones found via `-p`
class TestStrictMode(unittest.TestCase):
    def setUp(self):
        kurt.run_state.strict_mode = True
        self.trusted = list(kurt.run_state.trusted_paths)

    def tearDown(self):
        kurt.run_state.strict_mode = False
        kurt.run_state.trusted_paths[:] = self.trusted

    def check(self, source: str, tmp: str) -> None:
        path = os.path.join(tmp, 'exercise.kurt')
        with open(path, 'w') as fh:
            fh.write(source)
        kurt.load_file(path, copy.deepcopy(kurt.initial_kb), main=False)

    def test_rejects_unproven_statements(self):
        for source in ['prop A\nuse A\n', 'prop A\ntodo A\n', 'notation _lt_ 20 20\nprop _lt_ 0\nchain lt\n',
                       'notation _plus_ 60 60\nbuiltin _plus_ add\n',       # a `calc` binding is like an axiom
                       'notation _plus_ 60 60\nsym plus\n', 'notation _plus_ 60 60\nflat plus\n',   # so are `sym` and `flat`
                       'load set\nconst f\nset f(_)\n']:     # and the sort of the values of a mapping (todo 103)
            with self.subTest(source=source), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaises(kurt.KurtException) as caught:
                    self.check(source, tmp)
                self.assertIn('-strict', caught.exception.msg)   # (refused for `--strict`, not for another reason)

    def test_a_chain_needs_its_rules_proved_before_it(self):
        # todo 3 (2026-10-14; before, `chain` was refused with --strict): it generates no rules, each
        # of them must be a fact before it, and its notation uses them; a missing one is named
        with tempfile.TemporaryDirectory() as tmp:
            self.check('load natural\nnotation _≺_ 20 20\ndef $x ≺ $y iff $x < $y   "prec"\nshow ($a ≺ $b) and ($b ≺ $c) implies ($a ≺ $c)\nproof\n    assume ($a ≺ $b) and ($b ≺ $c)\n        $a < $b\n        $b < $c\n        ($a < $b) and ($b < $c)\n        $a < $c\n        $a ≺ $c\nqed\nchain ≺\nconst p, q, r\nshow (p ≺ q) and (q ≺ r) implies p ≺ r\nproof\n    assume (p ≺ q) and (q ≺ r)\n        p ≺ q\n          ≺ r\nqed\n', tmp)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(kurt.KurtException) as caught:      # `x R y` for `y = x + 1` isn't transitive
                self.check('load natural\nnotation _R_ 20 20\ndef $x R $y iff $y = $x + 1\nchain R\n', tmp)
            self.assertIn('show ($a R $b) and ($b R $c) implies ($a R $c)', caught.exception.msg)

    def test_a_chain_has_at_most_three_operators(self):
        kurt.run_state.strict_mode = False
        result = kurt.check_text('notation _a1_ 20 20, _a2_ 20 20, _a3_ 20 20, _a4_ 20 20\nchain a1 a2 a3 a4\n')
        self.assertIn('at most three operators', result.error or '')

    def test_requires_declarations(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(kurt.KurtException) as caught:    # (without --strict an error too: `B` isn't a statement)
                self.check('load propositional\nB implies B\n', tmp)
            self.assertIn('`B` not declared', caught.exception.msg)
        with tempfile.TemporaryDirectory() as tmp:
            self.check('load propositional\nprop B\nB implies B\n', tmp)

    def test_accepts_proofs_from_packaged_theories(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.check('load propositional\nprop A\nshow A implies A\nproof\n    assume A\n        A\ntrue\n', tmp)

    def test_use_in_sandbox_is_harmless(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.check('prop A\nsandbox\n    use A\ntrue\n', tmp)

    def test_trusts_theories_from_the_path(self):
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as teacher:
            with open(os.path.join(teacher, 'axioms.kurt'), 'w') as fh:
                fh.write('prop P\nuse P "p"\n')
            kurt.run_state.trusted_paths.append(kurt.Path(teacher))
            search = kurt.run_state.theory_path[:]
            kurt.run_state.theory_path.insert(1, kurt.Path(teacher))
            try:
                self.check('load axioms\nP\n', tmp)
            finally:
                kurt.run_state.theory_path[:] = search


if __name__ == '__main__':
    unittest.main()
