import copy
import unittest

import kurt.kurt as kurt

# an operator written with its holes, `_+_`, `-_`, `_!` (todo 73, the first step): the operator as a term; applied to
# arguments it is an error (todo 96) (proofs/debug/operators-with-holes.kurt has the proofs)


NUMBER_KB = copy.deepcopy(kurt.initial_kb)
kurt.load_file('number.kurt', NUMBER_KB)


def scanned(text: str) -> list[tuple]:
    return [(t.value, t.shaped) for t in kurt.scan_string(text, NUMBER_KB) if t.label != 'END']


class TestShapedOperators(unittest.TestCase):
    def test_the_shapes(self):
        # the token is the operator's shape, as its terms store it (todo 73)
        self.assertEqual(scanned('_+_ -_ _-_'), [('_+_', 'infix'), ('-_', 'prefix'), ('_-_', 'infix')])
        self.assertEqual(scanned('_∧_'), [('_and_', 'infix')])
        self.assertEqual(scanned('_implies_'), [('_implies_', 'infix')])

    def test_other_underscores_are_left_alone(self):
        # the shapes of `arity`, a name that is no operator
        self.assertEqual([shaped for _, shaped in scanned('arity g (_,_,_)') if shaped], [])
        self.assertEqual([shaped for _, shaped in scanned('(_,_)') if shaped], [])

    def test_applied_it_is_an_error(self):
        # a shape names an operator; applied, it is an error that says to write the arguments in its holes (todo 96)
        for text in ('a + b = _+_(a, b)', 'a + b = _+_ a b', '- a = -_(a)', 'a + b = _+_(a)', 'not_(a = b)'):
            result = kurt.Session().check_text(f'load number\nconst a, b\nuse {text}\n')
            self.assertIn('is the shape of an operator, which names it', ''.join(str(e) for e in result.errors), text)

    def test_the_wrong_shape_is_an_error(self):
        result = kurt.Session().check_text('load number\nconst a\nshow _not_(a, a)\n')
        self.assertIn('is the infix operator `not` with its holes, but `not` is a prefix operator (write `not_`)', ''.join(str(e) for e in result.errors))

    def test_an_operator_that_is_not_declared_is_an_error(self):
        # (before 2026-11-01 `_+_` without `number` was a new constant of that name)
        result = kurt.Session().check_text('load group\nconst R\nuse group(R, _+_, 0, -_)\n')
        self.assertIn('`_+_` is `+` with its holes, but `+` is no operator here', ''.join(str(e) for e in result.errors))

    def test_a_word_prefix_operator_with_its_hole(self):
        # `not_`: the word and the `_` are separate tokens (before 2026-11-23 it was `not` applied to a name `_`)
        self.assertEqual(scanned('not_'), [('not_', 'prefix')])
        self.assertEqual(scanned('not_(a)')[0], ('not_', 'prefix'))

    def test_a_function_symbol_with_its_hole(self):
        # a function symbol is passed with its holes, `g_`, `h__` (todo 99); the bare name is an error that says so, and
        # one hole for a symbol of two arguments too (before 2026-11-23 `g_` was `g` applied to a name `_`, and accepted)
        self.assertTrue(kurt.Session().check_text('load number, group\nconst g\narity g 1\nuse group(ℝ, _+_, 0, g_)\n').ok)
        result = kurt.Session().check_text('load number, group\nconst g\narity g 1\nuse group(ℝ, _+_, 0, g)\n')
        self.assertIn('is written with its holes, as every operator is: `g_`, not `g`', ''.join(str(e) for e in result.errors))
        result = kurt.Session().check_text('load number, group\nconst h\narity h 2\nuse group(ℝ, _+_, 0, h_)\n')
        self.assertIn('`h_` has one hole, but the function symbol `h` takes 2 arguments -- write it with a hole for each, `h__`',
                      ''.join(str(e) for e in result.errors))

    def test_printed_with_its_holes(self):
        # an operator as a term is printed in the shape it was written in
        line = lambda text: kurt.expr_normal(kurt.parse_expression(kurt.PeekableGenerator(kurt.scan_string(text, NUMBER_KB)), NUMBER_KB, 0), NUMBER_KB)
        self.assertIn('(_+_, -_, _-_)', line('g(_+_, -_, _-_)'))

    def test_the_old_form_in_round_brackets_is_an_error(self):
        # `(+)` was the older form of `_+_` (until 2026-12-04): the error says the form with holes, both for `-`
        for text, hole in (('g((*))', '`_*_`'), ('g((-))', '`_-_` or `-_`')):
            with self.assertRaises(kurt.KurtException) as caught:
                kurt.parse_expression(kurt.PeekableGenerator(kurt.scan_string(text, NUMBER_KB)), NUMBER_KB, 0)
            self.assertIn('is no longer an operator as a term: write it with its holes, ' + hole, str(caught.exception))



if __name__ == '__main__':
    unittest.main()
