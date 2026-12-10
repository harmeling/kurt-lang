import unittest

import kurt.kurt as kurt


class TestInfo(unittest.TestCase):
    def test_info_shows_declaration_def_and_facts_mentioning_the_symbol(self):
        result = kurt.check_text(
            'load number\n'
            'calc on\n'
            'def four = 2 + 2\n'
            'four = 4\n'
            'info four\n'
        )
        self.assertTrue(result.ok, result.error)
        self.assertIn('const four', result.output)
        # what `info` printed (the lines 3 and 4 are in the output anyway, as checked)
        info = result.output.split('const four', 1)[1]
        self.assertIn('def four = (2 + 2)', info)
        self.assertIn('four = 4', info)

    def test_info_on_unknown_symbol_says_so(self):
        result = kurt.check_text('load number\ninfo nonexistent\n')
        self.assertTrue(result.ok, result.error)
        self.assertIn('nothing known about `nonexistent`', result.output)

    def test_info_alone_is_syntax_and_theory(self):
        # todo 73, step 4: `info` alone shows every declaration and every fact (before, an error)
        result = kurt.check_text('prop A\nuse A "a"\ninfo\n')
        self.assertTrue(result.ok, result.error)
        listing = result.output.split('\n', 3)[-1]          # (after the lines of `prop A` and `use A`)
        self.assertIn('prop A ', listing)
        self.assertIn('notation _and_ 16 16', listing)
        self.assertIn('; proof.kurt:2', listing)

    def test_info_and_theory_find_every_shape_of_a_token(self):
        # `info -` and `theory -` find the facts with `_-_` and with `-_` (the heads are stored as shapes), `theory f` those
        # with `f_`; before, `info -` found none
        text = 'load number\narity f 1\nuse f 1 = 2 "a"\nuse - 1 = 0 "c"\ninfo -\ntheory f\n'
        result = kurt.check_text(text)
        self.assertTrue(result.ok, result.error)
        self.assertIn('"double-negation"', result.output)
        self.assertIn('"sub-inverse"', result.output)
        self.assertIn('"c"', result.output)
        self.assertIn('(f 1) = 2 "a"', result.output)

    def test_info_with_two_arguments_is_an_error(self):
        result = kurt.check_text('info a b\n')
        self.assertFalse(result.ok)
        self.assertIn('wrong arguments', result.error or '')

    def test_info_does_not_confuse_a_symbol_with_a_loaded_file_of_the_same_name(self):
        import tempfile
        from pathlib import Path

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'four.kurt'
            path.write_text('prop FileMarker\nuse FileMarker "file-marker"\n', encoding='utf-8')
            result = kurt.check_text(
                f'load "{path}"\n'
                'load number\n'
                'calc on\n'
                'def four = 2 + 2\n'
                'four = 4\n'
                'info four\n'
            )
            self.assertTrue(result.ok, result.error)
            self.assertIn('const four', result.output)
            info = result.output.split('const four', 1)[1]        # (what `info` printed)
            self.assertIn('def four = (2 + 2)', info)
            self.assertNotIn('FileMarker', result.output)


if __name__ == '__main__':
    unittest.main()
