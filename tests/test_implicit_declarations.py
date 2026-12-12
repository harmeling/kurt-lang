import unittest

import kurt.kurt as kurt


class TestImplicitDeclarations(unittest.TestCase):
    def test_syntax_declaration_still_reports_the_constant_inferred_by_first_use(self):
        result = kurt.check_text(
            'load set\n'
            'notation _⊙_ 70 70\n'
            'const G, e, inv\n'
            'use $a ∈ G ∧ $b ∈ G ⇒ $a ⊙ $b ∈ G "G-closed"\n'
        )

        self.assertTrue(result.ok, result.error)
        self.assertIn('const _⊙_', result.output)
        declaration = next(event for event in result.events if event['text'] == 'const _⊙_')
        self.assertEqual((declaration['kind'], declaration['reason']), ('declaration', 'added constant'))

    def test_an_inferred_declaration_of_an_operator_reads_back(self):
        # each inference is printed as the declaration it stands for, so an operator and a function symbol by their
        # shape (todo 73: `prop xor 0 1 2` is an error that says `_xor_`)
        text = 'load equality\nsort set real\ndefault real\ninfix ++ 50 50\narity g 1\ninfix xor 14 14\nconst c\nuse c ++ c = g c\nprop A, B\nuse A xor B\n'
        result = kurt.check_text(text)
        self.assertTrue(result.ok, result.error)
        inferred = [event['text'] for event in result.events
                    if any(why in event.get('reason', '') for why in ('added statement places', 'sort by default'))]
        self.assertEqual(inferred, ['real _++_ 0 1 2', 'real g_ 0 1', 'prop _xor_ 0 1 2'])
        again = kurt.check_text(text.replace('use c ++ c = g c\n', '').replace('use A xor B\n', '') + '\n'.join(inferred) + '\n')
        self.assertTrue(again.ok, again.error)

    def test_a_declared_sort_is_echoed(self):
        # `var x` shows `added variable`; `set x` shows the sort that was declared (it printed nothing)
        result = kurt.check_text('load set\nvar x\nset x\nconst A\nset A\n')
        self.assertTrue(result.ok, result.error)
        declared = [(event['text'], event['reason']) for event in result.events if 'sort declared' in event.get('reason', '')]
        self.assertEqual(declared, [('set x', '3 sort declared'), ('set A', '5 sort declared')])

    def test_first_use_reports_all_inferred_declarations(self):
        result = kurt.check_text('use P a\n')

        self.assertTrue(result.ok, result.error)
        declarations = [(event['text'], event['reason']) for event in result.events
                        if event['kind'] == 'declaration']
        self.assertEqual(declarations, [
            ('const P', 'added constant'),
            ('const a', 'added constant'),
            ('prop P 0', 'added statement places'),
        ])
        self.assertNotIn('new constant', result.output)

    def test_the_inferred_declarations_come_before_the_line(self):
        # where they would be written in the file (todo 100): in the output and in the events
        result = kurt.check_text('use A implies B\nuse A\nB\n')
        self.assertTrue(result.ok, result.error)
        texts = [line.split(';')[0].strip() for line in result.output.splitlines() if ';' in line]
        self.assertEqual(texts[:6], ['const A', 'const B', 'prop A 0', 'prop B 0', '1  use A implies B', '2  use A'])
        events = [(event['line'], event['kind'], event['text']) for event in result.events if event['text']]
        self.assertEqual(events[:5], [(1, 'declaration', 'const A'), (1, 'declaration', 'const B'),
                                      (1, 'declaration', 'prop A 0'), (1, 'declaration', 'prop B 0'),
                                      (1, 'assumed', 'use A implies B')])

    def test_the_declarations_of_a_line_opening_a_block_are_written_at_its_level(self):
        # `assume C` opens a block: `const C` goes before it, with its indentation (not the block's)
        result = kurt.check_text('assume C\n    C\n')
        self.assertTrue(result.ok, result.error)
        lines = result.output.splitlines()
        at = next(i for i, line in enumerate(lines) if 'assume C' in line)
        self.assertEqual([line.split(';')[0].rstrip() for line in lines[at - 2:at + 1]],
                         ['      const C', '      prop C 0', '   1  assume C'])

    def test_a_fixed_variable_of_an_assumption_is_no_new_constant(self):
        # in `assume $x ∈ $A ∧ $x ∈ $B`, `$x` is one object until the block closes; a fact derived
        # there didn't make it a constant (`const $x ; added constant`, found 2026-10-11)
        result = kurt.check_text(
            'load set\n'
            'show $x ∈ $A ∧ $x ∈ $B ⇒ $x ∈ $B\n'
            'proof\n'
            '    assume $x ∈ $A ∧ $x ∈ $B\n'
            '        $x ∈ $B\n'
            'qed\n'
        )

        self.assertTrue(result.complete, result.error)
        declarations = [event['text'] for event in result.events if event['kind'] == 'declaration']
        self.assertEqual(declarations, [])

    def test_explicit_roles_and_definitions_are_not_reported_twice(self):
        variable = kurt.check_text(
            'load equality\n'
            'notation _⊙_ 70 70\n'
            'var ⊙\n'
            'use $a ⊙ $b = $a ⊙ $b\n'
        )
        definition = kurt.check_text('load equality\ndef c = a\n')

        self.assertTrue(variable.ok, variable.error)
        self.assertNotIn('const _⊙_', variable.output)
        self.assertNotIn('const ⊙', variable.output)
        self.assertTrue(definition.ok, definition.error)
        self.assertNotIn('const c', definition.output)
        self.assertNotIn('prop c', definition.output)
        self.assertIn('const a', definition.output)

    def test_semantic_operator_declarations_report_the_roles_they_imply(self):
        flat = kurt.check_text('notation _f_ 20 20\nflat f\n')
        chain = kurt.check_text('notation _r_ 20 20\nchain r\n')

        self.assertTrue(flat.ok, flat.error)
        self.assertIn('const _f_', flat.output)
        self.assertTrue(chain.ok, chain.error)
        self.assertIn('const _r_', chain.output)
        self.assertIn('prop _r_ 0', chain.output)


if __name__ == '__main__':
    unittest.main()
