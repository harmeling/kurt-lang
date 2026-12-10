import glob
import os
import subprocess
import sys
import tempfile
import unittest

import kurt.kurt as kurt
from tests.utils import PROJECT_ROOT

# todo 100 (2026-12-03): (a) with `--all-lines` the output of a file shows its empty lines and its
# comment lines too, as written, with their numbers (not by default); (b) `kurt --annotate FILE` writes
# the file with each checked line's reason as a comment -- only comments are added, the lines keep
# their numbers -- a file that checks again


def check(text: str, **options) -> kurt.CheckResult:
    return kurt.Session(kurt.RunConfig(**{'all_lines': True, **options})).check_text(text, name='proof.kurt')


def annotate(text: str) -> tuple[str, kurt.CheckResult]:
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, 'proof.kurt')
        with open(path, 'w', encoding='utf-8') as fh:
            fh.write(text)
        return kurt.annotated_text(path)


def annotate_again(path: str, text: str) -> str:
    return kurt.annotated_text(path, text=text)[0]


class TestCommentLinesInTheOutput(unittest.TestCase):
    def test_not_by_default(self):
        result = check('; modus ponens\n\nuse A\n', all_lines=False)
        self.assertNotIn('modus ponens', result.output)
        self.assertTrue(result.output.splitlines()[0].startswith('      const A'), result.output)

    def test_comment_and_empty_lines_as_written(self):
        result = check('; modus ponens\n\nuse A implies B\nuse A\nshow B\nproof\n    ; the rule\n    B\n')
        lines = result.output.splitlines()
        self.assertEqual(lines[0], '   1  ; modus ponens')            # the first line of the file is the first of the output
        self.assertEqual(lines[1], '   2')
        self.assertIn('   7      ; the rule', lines)                  # its indentation as written
        self.assertLess(lines.index('   2'), lines.index('      const A                                   ; added constant'))

    def test_without_line_numbers(self):
        result = check('; modus ponens\nuse A\n', line_numbers=False)
        self.assertEqual(result.output.splitlines()[0], '; modus ponens')

    def test_no_events(self):
        # `--json` and the editors: only the lines that are checked
        result = check('; modus ponens\n\nuse A\n')
        self.assertEqual([e['line'] for e in result.events if e.get('kind') != 'text'], [1 + 2] * 3)
        self.assertNotIn('modus ponens', str(result.events))

    def test_a_loaded_file_prints_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            with open(os.path.join(tmp, 'lemma.kurt'), 'w', encoding='utf-8') as fh:
                fh.write('; the lemma\n\nuse A "a"\n')
            with open(os.path.join(tmp, 'main.kurt'), 'w', encoding='utf-8') as fh:
                fh.write('load lemma\nA\n')
            result = kurt.Session().check_file(os.path.join(tmp, 'main.kurt'))
        self.assertTrue(result.ok, result.error)
        self.assertNotIn('the lemma', result.output)

    def test_not_inside_a_skipped_block(self):
        # the rest of an `expect` block after its error isn't read, and neither are its comments;
        # an empty line after the block is printed
        result = check('const a, b\nexpect "ProofError"\n    a = b\n    ; skipped\n\n    b = a\n\n; after\n')
        self.assertTrue(result.ok, result.error)
        self.assertNotIn('skipped', result.output)
        lines = result.output.splitlines()
        self.assertNotIn('   5', lines)
        self.assertIn('   7', lines)
        self.assertIn('   8  ; after', lines)

    def test_a_comment_with_the_reason_shows_it_once(self):
        result = check('use A                ; without proof\nA                    ; mine ; by 1\n')
        self.assertEqual(result.output.count('without proof'), 1, result.output)
        self.assertEqual(result.output.count('by 1'), 1, result.output)
        self.assertIn('; mine', result.output)


class TestAnnotate(unittest.TestCase):
    def test_only_comments_are_added(self):
        # the declarations Kurt inferred are not written: the lines keep their numbers
        text, result = annotate('; modus ponens\nuse A implies B\nuse A\nB   ; mine\n')
        self.assertTrue(result.ok, result.error)
        self.assertEqual(text, '; modus ponens\n'
                               'use A implies B                           ; without proof\n'
                               'use A                                     ; without proof\n'
                               'B   ; mine ; by 2(3)\n')

    def test_it_checks_again_and_annotates_to_itself(self):
        source = ('load propositional\n\nshow (A implies B) implies (not B implies not A)  "contra"\nproof\n'
                  '    assume A implies B\n        assume not B\n            assume A\n                B\n'
                  '                false\n            not A\n')
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, 'proof.kurt')
            with open(path, 'w', encoding='utf-8') as fh:
                fh.write(source)
            text, result = kurt.annotated_text(path)
            self.assertTrue(result.ok, result.error)
            self.assertEqual(len(text.splitlines()), len(source.splitlines()))
            again = kurt.Session().check_text(text, name=path)
            self.assertTrue(again.ok, again.error)
            self.assertEqual(annotate_again(path, text), text)
        self.assertIn('assume A implies B', text)
        self.assertIn('; claim "contra"', text)

    def test_a_statement_over_several_lines(self):
        # the reason goes to its last line
        text, result = annotate('load set\nuse {a,\n     b} = {b, a}\n')
        self.assertTrue(result.ok, result.error)
        lines = text.splitlines()
        self.assertEqual(lines[1], 'use {a,')
        self.assertTrue(lines[-1].startswith('     b} = {b, a}') and lines[-1].endswith('; without proof'), text)

    def test_a_failed_check(self):
        text, result = annotate('use A\nB\n')
        self.assertFalse(result.ok)
        self.assertEqual(text, '')


def run_cli(text: str, *options: str) -> tuple[subprocess.CompletedProcess, str, str]:
    # `kurt OPTIONS proof.kurt` in a directory of its own: the result, its files afterwards, the annotated file
    env = dict(os.environ)
    env['PYTHONPATH'] = str(PROJECT_ROOT / 'src') + os.pathsep + env.get('PYTHONPATH', '')
    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(tmp, 'proof.kurt'), 'w', encoding='utf-8') as fh:
            fh.write(text)
        result = subprocess.run([sys.executable, '-m', 'kurt.kurt', '--no-kurtc', *options, 'proof.kurt'],
                                cwd=tmp, env=env, capture_output=True, text=True, timeout=60)
        written = os.path.join(tmp, 'proof.annotated.kurt')
        annotated = ''
        if os.path.exists(written):
            with open(written, encoding='utf-8') as fh:
                annotated = fh.read()
        return result, ' '.join(sorted(os.listdir(tmp))), annotated


class TestAnnotateCommandLine(unittest.TestCase):
    def test_next_to_the_file(self):
        result, files, annotated = run_cli('use A\nA\n', '--annotate')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(files, 'proof.annotated.kurt proof.kurt')
        self.assertIn('wrote proof.annotated.kurt', result.stdout)
        self.assertIn('A                                         ; by 1\n', annotated)

    def test_to_standard_output(self):
        result, files, _ = run_cli('use A\nA\n', '--annotate', '-o', '-')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(result.stdout.startswith('use A   '), result.stdout)
        self.assertEqual(files, 'proof.kurt')

    def test_all_lines(self):
        plain, _, _ = run_cli('; a comment\nuse A\nA\n')
        self.assertNotIn('a comment', plain.stdout)
        full, _, _ = run_cli('; a comment\nuse A\nA\n', '--all-lines')
        self.assertIn('   1  ; a comment', full.stdout)

    def test_a_failed_check_writes_nothing(self):
        result, files, _ = run_cli('use A\nB\n', '--annotate')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('ProofError', result.stderr)
        self.assertEqual(files, 'proof.kurt')


class TestAnnotateTheTutorial(unittest.TestCase):
    # every lesson of the tutorial, annotated: it checks again, with as many `todo`s, and annotates to itself
    def test_the_tutorial(self):
        for path in sorted(glob.glob(str(PROJECT_ROOT / 'tutorial' / '*.kurt'))):
            with self.subTest(lesson=os.path.basename(path)):
                text, result = kurt.annotated_text(path)
                self.assertTrue(result.ok, result.error)
                with open(path, encoding='utf-8') as fh:
                    self.assertEqual(len(text.splitlines()), len(fh.read().splitlines()))
                again = kurt.Session().check_text(text, name=path)
                self.assertTrue(again.ok, again.error)
                self.assertEqual(len(again.todos), len(result.todos))
                self.assertEqual(annotate_again(path, text), text)


if __name__ == '__main__':
    unittest.main()
