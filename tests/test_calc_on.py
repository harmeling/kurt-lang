import unittest

import kurt.kurt as kurt


class TestCalcOn(unittest.TestCase):
    """`calc on` is like a `use` of the true equations and comparisons of numbers (doc/kurt-ref.md):
    a declaration of the file -- at the top level, once, from its line on, not exported, no `calc off`."""

    def test_from_its_line_on(self):
        result = kurt.check_text('load number\ncalc on\n2 + 3 = 5\n')
        self.assertTrue(result.ok, result.error)
        result = kurt.check_text('load number\n2 + 3 = 5\n')
        self.assertFalse(result.ok)

    def test_once(self):
        result = kurt.check_text('load number\ncalc on\ncalc on\n')
        self.assertFalse(result.ok)
        self.assertIn('already on', result.error or '')

    def test_not_inside_a_proof(self):
        result = kurt.check_text('load number\nshow 2 + 3 = 5\nproof\n    calc on\n    2 + 3 = 5\n')
        self.assertFalse(result.ok)
        self.assertIn('not allowed inside `proof`', result.error or '')

    def test_no_calc_off(self):
        result = kurt.check_text('load number\ncalc on\ncalc off\n')
        self.assertFalse(result.ok)
        self.assertIn('there is no `calc off`', result.error or '')

    def test_it_holds_in_the_blocks_after_it(self):
        result = kurt.check_text('load number\ncalc on\nshow 2 + 3 = 5\nproof\n    2 + 3 = 5\n')
        self.assertTrue(result.ok, result.error)


if __name__ == '__main__':
    unittest.main()
