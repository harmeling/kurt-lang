import unittest

import kurt.kurt as kurt


class TestListingReadsBack(unittest.TestCase):
    def test_a_listed_binder_has_its_power(self):
        # (2026-11-02: `binder forall` was listed without the 17 of `binder forall 17`; todo 73, step 4: the power is a
        # part of the notation, `notation forall__ 17`)
        result = kurt.check_text('load logic\nnotation\nbinder\n')
        self.assertTrue(result.ok, result.error)
        self.assertRegex(result.output, r'notation forall__ 17 +;')
        self.assertRegex(result.output, r'binder forall +;')

    def test_a_listed_binder_declares_the_same(self):
        result = kurt.check_text('notation big__ 30\nbinder big\nsyntax big\n')
        self.assertTrue(result.ok, result.error)
        listing = [line.split(';')[0].strip() for line in result.output.splitlines()[2:] if line.startswith(('notation', 'binder'))]
        again = kurt.check_text('\n'.join(listing) + '\nsyntax big\n')
        self.assertTrue(again.ok, again.error)
        self.assertIn('notation big__ 30', again.output)


if __name__ == '__main__':
    unittest.main()
