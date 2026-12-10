import os
import tempfile
import unittest

import kurt.kurt as kurt

# `help KEYWORD` shows examples (`KEYWORD_EXAMPLES`, todo 73 step 4): each one must be accepted, in the context
# given here (the declarations it is about), so that the help never shows a form Kurt refuses

CONTEXT = {
    'theory': 'load number\n',
    'syntax': 'load number\nconst c\n',
    'info': 'load number\n',
    'binder': 'notation sum_(_,_)_ 65\n',
    'flat': 'notation _+_ 60 60\n',
    'sym': 'notation _+_ 60 60\n',
    'chain': 'notation _=_ 50 50, _<=_ 50 50, _<_ 50 50\n',
    'prop': 'arity even 1\nnotation _&_ 16 16, _<_ 50 50\n',
    'tex': 'notation _+_ 60 60\narity f 1\nnotation g(_,_)\nconst alpha\n',
    'lean': 'notation _+_ 60 60\narity f 1\nconst pi\n',
    'builtin': 'notation _+_ 60 60, -_ 72\n',
    'use': 'load number\n',
}


class TestHelpExamples(unittest.TestCase):
    def test_each_example_is_accepted(self):
        here = os.getcwd()
        with tempfile.TemporaryDirectory() as directory:
            with open(os.path.join(directory, 'mytheory.kurt'), 'w') as f:
                f.write('const m\n')
            os.chdir(directory)                         # (`load mytheory.kurt`: a file next to this one)
            session = kurt.Session()                    # (one session: the theories are checked once)
            try:
                for keyword, examples in kurt.KEYWORD_EXAMPLES.items():
                    self.assertIn(keyword, kurt.keywords)
                    for example in examples:
                        code, _, comment = example.partition(' ;')
                        with self.subTest(example=code.strip()):
                            self.assertTrue(comment.strip(), 'each example is explained by its comment')
                            result = session.check_text(CONTEXT.get(keyword, '') + code.strip() + '\n')
                            self.assertTrue(result.ok, result.error)
            finally:
                os.chdir(here)

    def test_help_shows_the_examples(self):
        result = kurt.check_text('help notation\n')
        self.assertTrue(result.ok, result.error)
        self.assertIn('notation g(_,_)           ; a function symbol of one argument, a pair', result.output)


if __name__ == '__main__':
    unittest.main()
