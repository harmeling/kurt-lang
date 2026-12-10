import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import kurt.kurt as kurt
from tests.utils import PROJECT_ROOT


# Complete accepted contradictions from dev/astra-suggestions.md, in git history, not just error-message tests.
CONTRADICTIONS = {
    'self_reference': '''load propositional
def liar iff not liar
assume liar
    not liar
    false
not liar
liar
false
''',
    'duplicate_batch': '''load propositional
def p iff true, p iff false
p
false
''',
    'indirect_cycle': '''load propositional
def p iff q, q iff not p
assume p
    q
    not p
    false
not p
q
p
false
''',
    'diagonal_argument': '''load propositional
const rel
notation _rel_ 50 50
def c rel $x iff not ($x rel $x)
assume c rel c
    not (c rel c)
    false
not (c rel c)
c rel c
false
''',
    'calculator_argument': '''load number
const plus
notation _plus_ 60 60
builtin _plus_ add
def c plus $x = 0
c plus 0 = 0
c plus 1 = 0
calc on
c = 0
calc off
0 plus 1 = 0
calc on
1 = 0
0 ≠ 1
calc off
not (0 = 1)
0 = 1
(0 = 1) and not (0 = 1)
false
''',
    'calculator_head': '''load number
notation _plus_ 60 60
builtin _plus_ add
def $x plus $y = 0
1 plus 0 = 0
calc on
1 = 0
0 ≠ 1
calc off
not (0 = 1)
false
''',
}


class TestDefinitionSoundness(unittest.TestCase):
    def test_complete_contradictions_are_rejected(self):
        for strict in (False, True):
            for name, source in CONTRADICTIONS.items():
                with self.subTest(strict=strict, proof=name):
                    result = kurt.Session(kurt.RunConfig(strict=strict)).check_text(source)
                    self.assertFalse(result.ok, result.output)
                    self.assertFalse(result.complete)
                    self.assertEqual(result.error_kind, 'EvalError', result.error)
                    if not strict:
                        # (by the check of `def`; with `--strict`, `builtin` and an undeclared `q`
                        # are refused before it)
                        self.assertIn('`def`', result.error or '')
                    self.assertNotIn('Proof checked', result.output)

    def test_strict_cli_rejects_contradictions(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'false.kurt'
            for name in ('self_reference', 'duplicate_batch', 'indirect_cycle', 'diagonal_argument'):
                with self.subTest(proof=name):
                    path.write_text(CONTRADICTIONS[name], encoding='utf-8')
                    run = subprocess.run([sys.executable, '-m', 'kurt', '--strict', '--json', '--no-kurtc', str(path)],
                                         env=dict(os.environ, PYTHONPATH=str(PROJECT_ROOT / 'src')),
                                         capture_output=True, text=True, timeout=30)
                    self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
                    self.assertFalse(json.loads(run.stdout)['complete'])

    def test_aliases_cannot_hide_recursion_or_redefinition(self):
        for definition in ('def p iff not q', 'def p iff true, q iff false'):
            with self.subTest(definition=definition):
                result = kurt.Session(kurt.RunConfig(strict=True)).check_text('load propositional\nalias q p\n' + definition + '\n')
                self.assertFalse(result.ok, result.output)
                self.assertEqual(result.error_kind, 'EvalError', result.error)

    def test_rejected_batch_leaves_no_definitions_or_declarations(self):
        for strict in (False, True):
            for bad in ('def p iff true, p iff false', 'def p iff true, q iff not q',
                        'def p iff q, q iff not p'):
                with self.subTest(strict=strict, definition=bad):
                    shell = kurt.Shell(kurt.RunConfig(strict=strict))
                    self.assertTrue(shell.start_text('load propositional\n').ok)
                    self.assertIn('EvalError', shell.feed(bad))
                    with shell.session._active():
                        self.assertFalse(shell.kb.is_const('p'))
                        self.assertFalse(shell.kb.is_const('q'))
                        self.assertFalse(shell.kb.is_bool('p'))
                        self.assertFalse(shell.kb.is_bool('q'))
                    self.assertIn('Error', shell.feed('p'))
                    self.assertNotIn('Error', shell.feed('def p iff true\np'))

    def test_conservative_definitions_still_work(self):
        sources = [
            'load group\nnotation _⊙_ 70 70\ndef $a ⊙ $b = $a\n',
            'load propositional\ndef p iff true, q iff p\np\nq\n',
            'load number\ndef square($x) = $x * $x\ncalc on\nsquare(3) = 9\n',
            'load equality\nnotation ⟨_⟩\nconst b\ndef q = ⟨b, b⟩\nq = ⟨b, b⟩\n',
            'load propositional\ndef negate(%A) iff not %A\nnegate(true) iff not true\n',
        ]
        for strict in (False, True):
            for source in sources:
                with self.subTest(strict=strict, source=source):
                    result = kurt.Session(kurt.RunConfig(strict=strict)).check_text(source)
                    self.assertTrue(result.complete, result.error)


if __name__ == '__main__':
    unittest.main()
