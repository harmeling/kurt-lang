import os
import tempfile
import unittest

import kurt.kurt as kurt

# the binding power of the body of a binder (plan step 9, dev/todo.md; todo 73, step 4: a part of its notation,
# `notation forall__ 17`, then `binder forall`) -- the operators that bind tighter than it are inside the body,
# `Q x x < 5 and R x` is `(Q x (x < 5)) and R x`; without a power the body is one tight argument: `Q x x < 5` is `(Q x x) < 5`

HEAD = '''load propositional, equality
notation _<_ 20 20
notation _+_ 60 60
const Q, P, R
prop P 1, R 1
'''


def parsed(declaration: str, *lines: str) -> list[str]:
    result = kurt.Session().check_text(HEAD + declaration + '\n' + '\n'.join(f'parse {line}' for line in lines) + '\n')
    assert result.ok, result.error
    return [l for l in result.output.splitlines() if l.startswith('(')]


class TestBinderPower(unittest.TestCase):
    def test_without_a_power_the_body_is_one_tight_argument(self):
        self.assertEqual(parsed('notation Q__\nbinder Q', 'Q x x < 5 and R x'), ['(and (< (Q x x) 5) (R x))'])

    def test_with_a_power_the_tighter_operators_are_in_the_body(self):
        self.assertEqual(parsed('notation Q__ 17\nbinder Q', 'Q x x < 5 and R x', 'Q x x + 1 < 5'),
                         ['(and (Q x (< x 5)) (R x))', '(Q x (< (+ x 1) 5))'])

    def test_an_application_is_the_body(self):
        self.assertEqual(parsed('notation Q__ 17\nbinder Q', 'Q x P x and R x'), ['(and (Q x (P x)) (R x))'])

    def test_a_power_for_one_of_a_list(self):
        self.assertEqual(parsed('const S\nnotation Q__ 17, S__\nbinder Q, S', 'S x x < 5', 'Q x x < 5'), ['(< (S x x) 5)', '(Q x (< x 5))'])

    def test_a_tuple_shape_takes_the_power_of_its_body(self):
        self.assertEqual(parsed('notation Q_(_,_)_ 17\nbinder Q', 'Q x (1, 2) x < 5 and R x'), ['(and (Q x (() (, 1 2)) (< x 5)) (R x))'])

    def test_a_binder_named_by_its_shape(self):
        # `binder sum_(_,_)_` as `binder sum` (and `binder Q__`): a declaration about a function symbol names it by its shape
        self.assertEqual(parsed('notation Q_(_,_)_ 17\nbinder Q_(_,_)_', 'Q x (1, 2) x < 5'), ['(Q x (() (, 1 2)) (< x 5))'])
        self.assertEqual(parsed('const S\nnotation Q_(_,_)_ 17, S__ 17\nbinder Q_(_,_)_, S__', 'S x x < 5'), ['(S x (< x 5))'])

    def test_a_binder_named_by_another_shape_is_an_error(self):
        result = kurt.Session().check_text(HEAD + 'notation Q_(_,_)_ 17\nbinder Q_(_)_\n')
        self.assertFalse(result.ok)
        self.assertIn('name it so, `Q_(_,_)_`', str(result.error))

    def test_the_power_goes_with_the_declaration_into_a_loader(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, 'quant.kurt'), 'w', encoding='utf-8') as f:
                f.write(HEAD + 'notation Q__ 17\nbinder Q\nuse Q x (x < 5) "q"\n')
            session = kurt.Session(kurt.RunConfig(paths=(d,)))
            result = session.check_text('load quant\nparse Q x x < 5 and R x\n')
            self.assertTrue(result.ok, result.error)
            self.assertIn('(and (Q x (< x 5)) (R x))', result.output)

    def test_a_power_is_a_positive_number(self):
        for power in (90, 100):
            result = kurt.Session().check_text(HEAD + f'notation Q__ {power}\nbinder Q\n')
            self.assertTrue(result.ok, (power, result.error))
        result = kurt.Session().check_text(HEAD + 'notation Q__ 0\n')
        self.assertEqual(result.error_kind, 'EvalError')

    def test_the_power_with_binder_is_an_error_that_says_the_notation(self):
        # (todo 73, step 4: before, `binder Q 17`)
        result = kurt.Session().check_text(HEAD + 'notation Q__\nbinder Q 17\n')
        self.assertEqual(result.error_kind, 'EvalError')
        self.assertIn('`notation Q__ 17`, then `binder Q`', result.error or '')

    def test_a_power_without_binder_is_an_error_where_it_is_used(self):
        result = kurt.Session().check_text(HEAD + 'notation Q__ 17\nparse Q x x\n')
        self.assertEqual(result.error_kind, 'ParseError')
        self.assertIn('only a binder reads', result.error or '')

    def test_the_power_is_listed_with_the_notation(self):
        result = kurt.check_text('notation big__ 30\nbinder big\nsyntax big\n')
        self.assertTrue(result.ok, result.error)
        self.assertRegex(result.output, r'notation big__ 30 +;')
        self.assertRegex(result.output, r'binder big +;')

    def test_an_infix_binder_has_no_power(self):
        result = kurt.Session().check_text(HEAD + 'notation _|_ 10 10\nbinder | 17\n')
        self.assertEqual(result.error_kind, 'EvalError')


class TestNested(unittest.TestCase):
    # `nested forall, exists`: which binders take a list of variables
    def test_a_nested_binder_repeats_for_a_list(self):
        self.assertEqual(parsed('notation Q__ 17\nbinder Q\nnested Q', 'Q x, y x < y'), ['(Q x (Q y (< x y)))'])

    def test_a_binder_that_is_not_nested_refuses_a_list(self):
        result = kurt.Session().check_text(HEAD + 'notation Q__\nbinder Q\nparse Q x, y x < y\n')
        self.assertFalse(result.ok)

    def test_only_a_binder_can_be_nested(self):
        result = kurt.Session().check_text(HEAD + 'nested P\n')
        self.assertEqual(result.error_kind, 'EvalError')

    def test_nested_goes_with_the_binder_into_a_loader(self):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, 'quant.kurt'), 'w', encoding='utf-8') as f:
                f.write(HEAD + 'notation Q__ 17\nbinder Q\nnested Q\nuse Q x (x < 5) "q"\n')
            result = kurt.Session(kurt.RunConfig(paths=(d,))).check_text('load quant\nparse Q x, y x < y\n')
            self.assertTrue(result.ok, result.error)
            self.assertIn('(Q x (Q y (< x y)))', result.output)

    def test_the_quantifiers_are_nested(self):
        result = kurt.Session().check_text('load logic, number\nparse forall x > 0, y > 0 (x < y)\n')
        self.assertTrue(result.ok, result.error)
        self.assertIn('(forall (< 0 x) (forall (< 0 y) (< x y)))', result.output)


if __name__ == '__main__':
    unittest.main()
