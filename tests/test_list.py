import unittest

import kurt.kurt as kurt

# todo 73, step 4 (the author, 2026-12-07): there is no `list` keyword. A keyword alone lists its declarations (`load` the
# loaded files, `const`, `notation`, `sort`, ...), `syntax X`, `theory X` and `info X` ask about a symbol; no listing by file


class TestNoList(unittest.TestCase):
    def test_list_is_no_keyword(self):
        self.assertNotIn('list', kurt.keywords)
        result = kurt.check_text('const list, natural\nuse list = natural "a"\nlist = natural\n')
        self.assertTrue(result.ok, result.error)

    def test_a_keyword_alone_lists_what_list_listed(self):
        result = kurt.check_text('load natural\nload\nconst\nnotation\nsort\n')
        self.assertTrue(result.ok, result.error)
        self.assertIn('natural.kurt', result.output)
        self.assertRegex(result.output, r'const Nat +; level 1, natural.kurt:\d+')
        self.assertIn('notation _+_ 60 60', result.output)


if __name__ == '__main__':
    unittest.main()
