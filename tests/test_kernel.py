import copy
import io
import contextlib
import dataclasses
import os
import tempfile
import unittest
from pathlib import Path
from typing import cast

import kurt.kurt as kurt

from tests.utils import with_quantifiers, numbered


def run_with_certificates(text: str, name: str = 'kernel-test.kurt') -> list[kurt.Certificate]:
    # run `text` as a file, and return the certificates of its steps, in the order of the lines
    # (in a directory of its own, not in tests/: two runs of the suite at once wrote the same file;
    # `realpath`: one name for the file, the one the test looks it up by -- Kurt keeps the name it is given)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(os.path.realpath(tmp)) / name
        path.write_text(text, encoding='utf-8')
        kb = with_quantifiers(copy.deepcopy(kurt.initial_kb))
        with contextlib.redirect_stdout(io.StringIO()):
            kurt.load_file(str(path), kb)
        mine = sorted((line, certs) for (f, line), certs in kurt.run_state.certificates_by_line.items() if f == str(path))
        return [cert for _, certs in mine for cert, _ in certs]


class TestCertificates(unittest.TestCase):
    def test_each_step_has_a_certificate(self):
        certs = run_with_certificates('\n'.join([
            'prop A, B',
            'use A implies B',
            'use A',
            'B',                  # by the rule `A implies B`, with the fact `A`
            'A',                  # an instance of a fact
            'true',               # top-intro
        ]))
        self.assertEqual([(c.kind, c.form) for c in certs], [('rule', 'impl'), ('rule', 'fact'), ('top', '')])
        impl = certs[0]
        self.assertEqual([f.label for f in impl.facts], [''])
        self.assertEqual(kurt.expr_str(impl.facts[0].expr, kurt.initial_kb), 'A')

    def test_values_of_a_schema_rule(self):
        certs = run_with_certificates('\n'.join([
            'load logic',
            'prop P',
            'arity P 1',
            'const P, c',
            'use forall x P x',
            'P c',                # an instance of the stored fact `P $x`
        ]))
        cert = certs[-1]
        self.assertEqual(cert.form, 'fact')
        self.assertIn(['c'], [[kurt.expr_str(v, kurt.initial_kb)] for v in cert.values.values()])

    def test_premise_covered_by_two_conjunctions(self):
        # the premise `%A and %B` with the values `P and Q`, `R and S` is flattened to `P and Q and R and S`:
        # no part is a fact alone, each fact covers two of them, and the one that covers `P` doesn't fit
        # where `R` is the first part left (the kernel tries it, then the other fact)
        text = 'prop P, Q, R, S\nuse (%A and %B) implies (%A implies %B)  "r"\nuse P and Q\nuse R and S\n(P and Q) implies (R and S)'
        found = [v['as is'] for cert, v in check_during_run(text, lambda cert, kb: {})
                 if cert.kind == 'rule' and cert.rule is not None and cert.rule.label == 'r']
        self.assertEqual(found, [None])


def check_during_run(text: str, variants) -> list[tuple[kurt.Certificate, dict]]:
    # run `text`; for each certificate, `variants(cert, kb)` gives changed
    # certificates by name, which are checked right away (the knowledge base changes later on) --
    # returns each certificate with the kernel's verdict on it (`'as is'`) and on its variants
    seen = []
    verify = kurt.kernel_verify
    def recording(cert, kb):
        verdicts = {'as is': verify(cert, kb)}
        here = kurt.run_state.current_line[0]
        if here is None or not here[0].endswith('kernel-test.kurt'):
            return verdicts['as is']                # (a step of a theory it loads: checked when the cache is cold)
        for name, changed in variants(cert, kb).items():
            verdicts[name] = verify(changed, kb)
        seen.append((cert, verdicts))
        return verdicts['as is']
    kurt.kernel_verify = recording
    try:
        run_with_certificates(text)
    finally:
        kurt.kernel_verify = verify
    return seen


def token(name: str) -> kurt.Token:
    return kurt.Token('SYMBOL', name)


def value_named(cert, kb, text):
    return next(v for v in cert.values if kurt.expr_str(cert.values[v], kb) == text)


def fact_named(kb, text):
    return next(f for f in kb.all_theory() if kurt.expr_str(f.expr, kb) == text)


class TestKernelRejects(unittest.TestCase):
    # the certificates of real steps are accepted, and changing them in a way that makes the step
    # wrong gets them rejected

    def verdicts(self, text, variants, which=lambda cert: cert.kind == 'rule'):
        found = [v for cert, v in check_during_run(text, variants) if which(cert)]
        self.assertTrue(found, 'no such step')
        verdicts = found[0]
        self.assertIsNone(verdicts.pop('as is'))
        return verdicts

    def assert_rejected(self, verdicts, fragments):
        for name, fragment in fragments.items():
            self.assertIsNotNone(verdicts[name], f'the kernel accepts the wrong step "{name}"')
            self.assertIn(fragment, verdicts[name], name)

    def test_modus_ponens(self):
        def variants(cert, kb):
            copy_of_rule = kurt.Formula(kb, cert.rule.expr, '', '', '', '', '', '')
            copy_of_rule.simplified_expr = cert.expr
            return {'no facts': dataclasses.replace(cert, facts=[]),
                    'other goal': dataclasses.replace(cert, goal=token('A')),
                    'unknown rule': dataclasses.replace(cert, rule=copy_of_rule)}
        v = self.verdicts('prop A, B\nuse A implies B\nuse A\nB', variants)
        self.assert_rejected(v, {'no facts': 'does not follow', 'other goal': 'is not the goal',
                                 'unknown rule': 'not in the theory'})

    def test_nary_case_elimination(self):
        def variants(cert, kb):
            wrong_rule = fact_named(kb, 'A or B or C')
            return {
                'missing case': dataclasses.replace(cert, facts=cert.facts[:-1]),
                'wrong order': dataclasses.replace(cert, facts=[cert.facts[0], cert.facts[2], cert.facts[1], *cert.facts[3:]]),
                'other goal': dataclasses.replace(cert, goal=token('A')),
                'wrong rule': dataclasses.replace(cert, rule=wrong_rule),
                'no rule': dataclasses.replace(cert, rule=None),
            }
        text = '\n'.join([
            'load propositional', 'prop A, B, C, G', 'use A or B or C',
            'use A implies G', 'use B implies G', 'use C implies G', 'G',
        ])
        v = self.verdicts(text, variants, which=lambda cert: cert.kind == 'case-elim')
        self.assert_rejected(v, {
            'missing case': 'exactly one implication',
            'wrong order': 'does not prove the goal from its alternative',
            'other goal': 'does not prove the goal from its alternative',
            'wrong rule': 'not general binary disjunction elimination',
            'no rule': 'not in the theory',
        })

    def test_free_variable_of_the_goal_gets_no_value(self):
        def variants(cert, kb):
            return {'value': dataclasses.replace(cert, values={**cert.values, **{y: token('c') for y in cert.fixed}})}
        v = self.verdicts('prop P\narity P 1\nconst P, c\nuse P $x\nP $y', variants)
        self.assert_rejected(v, {'value': 'got a value'})

    def test_premise_variable_stays_generic(self):
        # from `R $a c` the premise `∀ $x (R $x $T)` holds with `$T = c`; with the fact `R $b $b`,
        # `$T` would have to be the fresh variable for `$x` itself
        def variants(cert, kb):
            (e,) = cert.premise_fresh
            other = fact_named(kb, 'R $b $b')
            b = next(t.value for t in kurt.get_token_set(other.simplified_expr) if str(t.value).startswith('$'))
            values = {**cert.values, value_named(cert, kb, 'c'): token(e), b: token(e)}
            return {'eigen': dataclasses.replace(cert, facts=[other], values=values)}
        text = '\n'.join(['load logic', 'prop R, Q', 'arity R 2', 'const R, Q, c',
                          'use (forall $x (R $x $T)) implies Q', 'use R $a c', 'use R $b $b', 'Q'])
        self.assert_rejected(self.verdicts(text, variants), {'eigen': 'depends on the fresh variables'})

    def test_the_fresh_variables_are_fresh(self):
        # the `∀` premise stripped with a constant, or with the variable an `assume` fixed: "for all"
        # out of "for this one" -- accepted until 2026-10-14 (the kernel only checked that the names
        # got no value; found by the kernel bug hunt)
        def variants(cert, kb):
            return {'a constant': dataclasses.replace(cert, premise_fresh=('c',)),
                    'a fixed variable': dataclasses.replace(cert, premise_fresh=('x',))}
        text = '\n'.join(['load logic', 'prop R, Q', 'arity R 2', 'const R, Q, c', 'var x',
                          'use (forall $x (R $x $T)) implies Q', 'use R $a c', 'assume R x x', '    Q'])
        self.assert_rejected(self.verdicts(text, variants), {'a constant': 'not fresh', 'a fixed variable': 'not fresh'})

    def test_no_capture(self):
        # `$T` in `∃ $y (R $y $T)` is one fixed term: it can't be the bound `$y`
        def variants(cert, kb):
            y = cert.expr[1][1].value
            other = fact_named(kb, 'exists $z (R $z $z)')
            values = {**cert.values, value_named(cert, kb, 'c'): token(y)}
            return {'capture': dataclasses.replace(cert, facts=[other], values=values)}
        text = '\n'.join(['load logic', 'prop R, Q', 'arity R 2', 'const R, Q, c',
                          'use (exists $y (R $y $T)) implies Q', 'use exists $z (R $z c)',
                          'use exists $z (R $z $z)', 'Q'])
        self.assert_rejected(self.verdicts(text, variants), {'capture': 'capture'})

    def test_statement_variable_captures_only_in_every_scope(self):
        # `%F` stands outside the binders too (`sep(%F)`): its value can't contain the `B` of `∃ B`, or
        # separation is Russell's paradox -- accepted until 2026-12-12 (a statement variable could
        # capture any variable bound where it stood; proofs/soundness/statement-variable-captures-only-in-every-scope.kurt)
        def membership(e, b):
            # the rule's `y ∈ B`, with `B` the variable of its `∃`
            match e:
                case [op, y, kurt.Token(value=v)] if v == b and isinstance(y, kurt.Token):
                    return op
                case [*children]:
                    return next((m for c in children if (m := membership(c, b)) is not None), None)
            return None
        def exists_variable(e, kb):
            match e:
                case [kurt.Token(value=op), cond, *_] if op == kurt.EXISTS_SYMBOL:
                    return kurt.k_bound(cond, kb)
                case [*children]:
                    return next((b for c in children if (b := exists_variable(c, kb)) is not None), None)
            return None
        def variants(cert, kb):
            if cert.rule is None or cert.rule.label not in ('sep', 'sep2-intro'):
                return {}
            f = next(v for v in cert.values if kb.is_bool(v) and kurt.expr_str(cert.values[v], kb).startswith('P '))
            p = cert.values[f][1]
            b = exists_variable(cert.expr, kb)
            assert b is not None
            value = [token(kurt.NOT_SYMBOL), [membership(cert.expr, b), p, token(b)]]
            forged = dataclasses.replace(cert, values={**cert.values, f: value})
            if cert.rule.label == 'sep2-intro':      # (the goal the forged value makes: the premise is checked after it)
                forged = dataclasses.replace(forged, goal=[cert.expr[2][0], value],
                                             facts=[fact_named(kb, '∀ A (∃ B (∀ y ((y ∈ B) ⇔ ((y ∈ A) ∧ (¬ (c ∈ B))))))')])
            return {'capture': forged}
        setup = ['load set', 'prop sep 0 1', 'def sep(%F)  ⇔  ∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ sub $p y %F)     "sep"',
                 'use sep(%F)', 'prop P 0', 'prop sep2 0 1']
        conclusion = '\n'.join(setup + ['∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ P(y))'])
        self.assert_rejected(self.verdicts(conclusion, variants, lambda cert: cert.rule is not None and cert.rule.label == 'sep'),
                             {'capture': 'would capture'})
        premise = '\n'.join(setup + ['use (∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ sub $p y %G)) ⇒ sep2(%G)     "sep2-intro"',
                                     'const c', 'use ∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ P(c))',
                                     'use ∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ ¬(c ∈ B))', 'sep2(P(c))'])
        self.assert_rejected(self.verdicts(premise, variants, lambda cert: cert.rule is not None and cert.rule.label == 'sep2-intro'),
                             {'capture': 'would capture'})

    def test_rule_with_sub(self):
        # "equal-elim", with a hole in the value of `%A`: another value for `$b` is rejected
        def variants(cert, kb):
            return {'other value': dataclasses.replace(cert, values={**cert.values, value_named(cert, kb, 'b'): token('a')})}
        text = 'load equality\nconst a, b, f\narity f 1\nuse a = b\nuse f a = a\nf b = a'
        v = self.verdicts(text, variants, lambda cert: cert.rule is not None and cert.rule.label == 'equal-elim')
        self.assert_rejected(v, {'other value': ''})

    def test_sorted_schema_value_is_checked_by_kernel(self):
        # Search skips `P d` because the rule variable has sort nat. A forged certificate must
        # not be able to select that fact and substitute the vec value in the independent kernel.
        def variants(cert, kb):
            other = fact_named(kb, 'P d')
            return {'wrong sort': dataclasses.replace(
                cert,
                facts=[other],
                values={**cert.values, value_named(cert, kb, 'c'): token('d')},
            )}
        text = '\n'.join([
            'sort nat, vec', 'var n', 'nat n', 'const c, d', 'nat c', 'vec d',
            'prop P 0', 'arity P 1', 'prop Q',
            'use (P n) implies Q "nat-only"', 'use P c', 'use P d', 'Q',
        ])
        verdicts = self.verdicts(text, variants,
                                 lambda cert: cert.rule is not None and cert.rule.label == 'nat-only')
        self.assert_rejected(verdicts, {'wrong sort': 'sort `nat`'})

    def test_one_sort_per_use(self):
        # the polymorphic binders of one use of a rule range over one sort
        # (proofs/soundness/one-sort-per-use.kurt): a certificate that gives one of them a fresh
        # variable of another sort than the others is rejected, whatever the search does
        def variants(cert, kb):
            # (one of the rule's `$$` binders gets a fresh variable over `real`, the others stay over `any`)
            poly = sorted(v for v in kurt.k_binder_variables(cert.expr, kb) if kurt.k_is_poly_variable(v))
            name = kurt.new_var_name()
            kurt.run_state.internal_variable_sorts[name] = frozenset({'real'})
            return {'two sorts': dataclasses.replace(cert, values={**cert.values, poly[0]: token(name)})}
        text = '\n'.join(['load natural', 'default any', 'const T', 'use 1 ∈ T',
                          'use ∀ z (z ∈ T ⇒ z = 1)', '∃! w (w ∈ T)'])
        verdicts = self.verdicts(text, variants,
                                 lambda cert: cert.rule is not None and cert.rule.label == 'existsunique-intro')
        self.assert_rejected(verdicts, {'two sorts': 'one sort per use'})

    def test_the_value_has_the_kind_of_its_variable(self):
        # a `$`-variable takes a term, a `%`-variable a formula: a certificate that gives `$x` the
        # formula `A` (with the fact `P A`), or `%B` the term `c` (with `R c`), is rejected --
        # the kernel checked only sorts until 2026-10-16 (soundness §8.39)
        def variants(cert, kb):
            v = value_named(cert, kb, 'c' if cert.rule.label == 'term-only' else 'A')
            other = fact_named(kb, 'P A' if cert.rule.label == 'term-only' else 'R c')
            new = token('A') if cert.rule.label == 'term-only' else token('c')
            return {'wrong kind': dataclasses.replace(cert, facts=[other], values={**cert.values, v: new})}
        # (since 2026-10-20 the type checker refuses `P A`, a statement at a term place, itself; it is
        # switched off here, so that the facts can be stated and the kernel's own check is what is tested)
        from unittest import mock
        with mock.patch.object(kurt, 'places_settled', lambda op, kb: False):
            self.check_the_kind_of_the_value(variants)

    def check_the_kind_of_the_value(self, variants):
        for label, text, fragment in [
                ('term-only', 'prop P 0, Q, A\narity P 1\nconst c\nuse (P $x) implies Q "term-only"\nuse P c\nuse P A\nQ', 'is not a term'),
                ('formula-only', 'prop R 0, Q, A\narity R 1\nconst c\nuse (R %B) implies Q "formula-only"\nuse R A\nuse R c\nQ', 'is not a formula')]:
            verdicts = self.verdicts(text, variants, lambda cert: cert.rule is not None and cert.rule.label == label)
            self.assert_rejected(verdicts, {'wrong kind': fragment})

    def test_a_bare_operator_is_no_formula(self):
        # the hole of "iff-subst" cut at an operator: `%b := =` (or `P`, a `bool` operator of arity
        # 2), `%a := ¬¬=`, `%A := R (%x c c)` -- the kernel read the bare operator as a formula by
        # the result its signature gives, applied (until 2026-10-16, soundness §8.40). The rest of
        # each certificate is right: the fact `R ((¬¬(=)) c c)` is the premise's instance
        def variants(cert, kb):
            if cert.rule.label != 'iff-subst':
                return {}
            hole = next(v for v, value in cert.values.items() if isinstance(value, list) and kurt.expr_str(value, kb).startswith('R '))
            x = cert.values[hole][1]
            iff = next(v for v, value in cert.values.items() if v != hole and isinstance(value, list) and kurt.expr_str(value, kb).startswith('not'))
            b = next(v for v in cert.values if v not in (hole, iff) and kurt.expr_str(cert.values[v], kb) == kurt.expr_str(cert.values[iff][1][1], kb))
            other = [v for v in cert.values if v not in (hole, iff, b)]
            changed = {}
            for name, op in [('%b := P', token('P'))] if 'P' in kurt.expr_str(cert.goal, kb) else [('%b := =', token('='))]:
                fact = fact_named(kb, 'R ((not (not P__)) c c)' if op.value == 'P' else 'R ((not (not _=_)) c c)')
                facts = [f if f.label != 'rnn' else fact for f in cert.facts]
                values = {**cert.values, hole: [token('R'), [x, token('c'), token('c')]], b: op,
                          iff: [token('not'), [token('not'), op]], **{v: op for v in other}}
                changed[name] = dataclasses.replace(cert, facts=facts, values=values)
            return changed
        # (since todo 32 the type checker refuses `R ((¬¬(=)) c c)` itself; it is switched off here, so
        # that the facts can be stated and the kernel's own check is what is tested)
        from unittest import mock
        with mock.patch.object(kurt, 'bare_operator_as_statement', lambda e, kb: False):
            for text, name in [('use R (not (not (P c c))) "rnn"\nuse R ((not (not P)) c c)\nR (P c c)', '%b := P'),
                               ('use R (not (not (c = c))) "rnn"\nuse R ((not (not _=_)) c c)\nR (c = c)', '%b := =')]:
                verdicts = self.verdicts('load propositional, equality\nprop R 0 1, P\narity R 1, P 2\nconst c\n' + text, variants,
                                         lambda cert: cert.rule is not None and cert.rule.label == 'iff-subst')
                self.assert_rejected({name: verdicts[name]}, {name: 'is not a formula'})



class TestKernelRejectsBlocks(unittest.TestCase):
    # closing `assume`, `let`, `pick`: real certificates are accepted, changed ones rejected

    def verdicts(self, text, kind, variants):
        found = [v for cert, v in check_during_run(text, variants) if cert.kind == kind]
        self.assertTrue(found, f'no {kind} step')
        verdicts = found[0]
        self.assertIsNone(verdicts.pop('as is'))
        return verdicts

    def assert_rejected(self, verdicts, fragments):
        for name, fragment in fragments.items():
            self.assertIsNotNone(verdicts[name], f'the kernel accepts the wrong step "{name}"')
            self.assertIn(fragment, verdicts[name], name)

    def test_impl_intro_and_not_intro(self):
        def variants(cert, kb):
            if cert.kind != 'impl-intro':
                return {}
            return {'other goal': dataclasses.replace(cert, goal=token('B')),
                    'not-intro': dataclasses.replace(cert, kind='not-intro', goal=[token('not'), token('A')])}
        text = 'load propositional\nprop A, B\nuse A implies B\nassume A\n    B\ntrue'
        v = self.verdicts(text, 'impl-intro', variants)
        self.assert_rejected(v, {'other goal': 'is not', 'not-intro': 'not `false`'})

    def test_forall_intro(self):
        def variants(cert, kb):
            if cert.kind != 'forall-intro':
                return {}
            return {'no forall': dataclasses.replace(cert, goal=cert.rule.expr)}
        text = 'load logic\nprop P\narity P 1\nconst P\nuse P $y\nlet x\n    P x\ntrue'
        self.assert_rejected(self.verdicts(text, 'forall-intro', variants), {'no forall': 'is not'})

    def test_exists_elim(self):
        def variants(cert, kb):
            if cert.kind != 'exists-elim':
                return {}
            return {'other goal': dataclasses.replace(cert, goal=[token('P'), token('c')]),
                    'not the last line': dataclasses.replace(cert, rule=cert.block.pick_fact)}
        text = 'load logic\nprop P, Q\narity P 1\nconst P, Q\nuse ∃ $x P $x\nuse P $y implies Q\npick c with P c\n    Q\nQ'
        v = self.verdicts(text, 'exists-elim', variants)
        self.assert_rejected(v, {'other goal': 'last line', 'not the last line': 'not the last line'})

    def test_no_constant_of_the_block_escapes(self):
        # a `pick` block whose last line mentions the witness `c` would let `c` escape (the
        # search never gets that far, so a fake last line `P c` is put into the block)
        verdicts = []
        verify = kurt.kernel_verify
        def recording(cert, kb):
            if cert.kind == 'exists-elim' and not verdicts:
                block = cert.block
                fake = kurt.Formula(block, block.pick_fact.expr, '', '', '', '', '', '')
                block.theory.append(fake)
                try:
                    verdicts.append(verify(dataclasses.replace(cert, rule=fake, goal=fake.expr), kb))
                finally:
                    block.theory.pop()
            return verify(cert, kb)
        kurt.kernel_verify = recording
        try:
            run_with_certificates('load logic\nprop P, Q\narity P 1\nconst P, Q\nuse ∃ $x P $x\nuse P $y implies Q\npick c with P c\n    Q\ntrue')
        finally:
            kurt.kernel_verify = verify
        self.assertTrue(verdicts)
        self.assertIsNotNone(verdicts[0], 'the witness escapes the `pick` block')
        self.assertIn('occur in', verdicts[0])


class TestCertCommand(unittest.TestCase):
    @staticmethod
    def output(text):
        with tempfile.TemporaryDirectory() as tmp:          # (not in tests/, see `run_with_certificates`)
            path = Path(os.path.realpath(tmp)) / 'cert-test.kurt'
            path.write_text(text, encoding='utf-8')
            kb = with_quantifiers(copy.deepcopy(kurt.initial_kb))
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                try:
                    kurt.load_file(str(path), kb, main=True)
                except kurt.KurtException:
                    pass
            return out.getvalue()

    def test_cert_shows_the_certificate(self):
        out = self.output('prop A, B\nuse A implies B\nuse A\nB\ncert 4\ncert')
        self.assertEqual(out.count('; goal:      `B`'), 2)        # `cert` alone: the last line with a step
        self.assertIn('; rule:      `A implies B` (line 2)', out)
        self.assertIn('; premise:   `A` (line 3)', out)
        self.assertIn('; kernel:    checked', out)

    def test_names_as_written(self):
        out = self.output('load equality\nconst a, b, f\narity f 1\nuse a = b\nuse f a = a\nf b = a\ncert 6')
        self.assertIn('; rule:      `(($a = $b) and (sub $x $a %A)) implies (sub $x $b %A)`', out)
        self.assertIn('; values:    $a := `a`', out)
        self.assertNotIn('$$', out.split('cert 6')[-1])     # no internal names

    def test_the_result_of_a_block_by_its_lines(self):
        # the result of a block is numbered by the lines of the block, so `cert` takes them too
        out = self.output('prop P\nassume P\n    P\ncert 2-3\ncert 7-8')
        self.assertIn('; lines 2-3:', out)
        self.assertIn('"impl-intro", closing the block `assume P`', out)
        self.assertIn('; lines 7-8: no certificate', out)

    def test_a_case_block_by_its_keyword(self):
        # `case B` opens an `assume` level: its closing said "closing the block `assume B`" (2026-10-14)
        out = self.output('load propositional\nprop A, B, C\nuse A or B\nuse A implies C\nuse B implies C\nshow C\nproof\n'
                          '    case A\n        C\n    case B\n        C\nqed\ncert 12')
        self.assertIn('"impl-intro", closing the block `case B`', out)

    def test_a_failed_line_has_no_certificate(self):
        out = self.output('load propositional\nprop A, B\nuse A\nexpect "ProofError"\n    A ∧ B\ncert 5')
        self.assertIn('; line 5: no certificate', out)


class TestShortForm(unittest.TestCase):
    # the reason printed for a step is the short form of its certificate: the rule applied to facts
    def output(self, text):
        return TestCertCommand.output(text)

    def test_short_forms(self):
        out = self.output('\n'.join(['load equality', 'prop A, B', 'const a, b, f', 'arity f 1',
                                      'use A implies B', 'use A', 'B', 'use a = b', 'use f a = a', 'f b = a',
                                      'A ∧ B', 'assume A', '    B', 'true']))
        self.assertTrue(numbered(out, 7, 'by 5(6)'), out)                    # the implication of line 5 with the fact of line 6
        self.assertTrue(numbered(out, 10, 'by equal-elim(8, 9)'), out)
        out_and = self.output('prop A, B\nuse A\nuse B implies B\nuse B\nA and B\n')
        self.assertTrue(numbered(out_and, 5, 'by and-intro(5a, 5b)'), out_and)
        self.assertIn('; 12-13 by impl-intro', out)          # numbered by its block, not by line 14
        self.assertTrue(numbered(out, 14, 'by top-intro'), out)

    def test_the_result_of_a_block_is_numbered_by_its_lines(self):
        # the result of a closed block used to have the number of the next line, which has a step
        # of its own: `or-elim(14, ...)` meant the block 11-13, not line 14
        out = self.output('\n'.join(['load propositional', 'prop A, B', 'use A ∨ B',
                                      'assume A', '    A ∨ B', 'assume B', '    A ∨ B',
                                      'assume ¬A', '    assume A', '        contradiction', '    ¬A',
                                      'A ∨ B']))
        self.assertIn('; 4-5 by impl-intro', out)
        self.assertIn('; 6-7 by impl-intro', out)
        self.assertIn('; 9-10 by not-intro', out)              # an inner block
        self.assertIn('; 8-11 by impl-intro', out)             # the outer one, to the end of its last line
        self.assertTrue(numbered(out, 11, 'by 9-10'), out)                     # used by its lines
        self.assertNotIn('; 6 by impl-intro', out)

    def test_comments_stay(self):
        out = self.output('prop A, B\nuse A implies B   ; the rule\nuse A\nB   ; modus ponens\nA\n')
        lines = out.splitlines()
        i = next(i for i, line in enumerate(lines) if line.lstrip(' 0123456789').startswith('B '))
        self.assertTrue(lines[i].endswith('; modus ponens'), lines[i])
        self.assertEqual(lines[i + 1].strip(), '; by 2(3)')
        self.assertTrue(any(line.lstrip(' 0123456789').startswith('use A implies B') and line.endswith('; the rule') for line in lines))
        self.assertTrue(numbered(out, 5, 'by 3'), out)    # no comment: as before


def outside_copy(f: kurt.Formula, kb) -> kurt.Formula:
    # the same formula, but not the fact of the theory: a forged certificate may cite it, the kernel finds it nowhere
    other = kurt.Formula(kb, f.expr, '', '', '', '', '', '')
    other.simplified_expr = f.simplified_expr
    return other


def block_with(cert: kurt.Certificate, **changes) -> kurt.Certificate:
    # the certificate of closing a block, with a changed copy of its level (the level itself stays as it is)
    block = copy.copy(cert.block)
    for name, value in changes.items():
        setattr(block, name, value)
    return dataclasses.replace(cert, block=block)


class WithoutRole:
    # a level as the kernel reads it, but no symbol has the engine role `role` (every real file loads
    # logic, which gives the negation and the universal quantifier their roles)
    def __init__(self, kb, role: str):
        self._kb, self._role = kb, role

    def __getattr__(self, name):
        return getattr(self._kb, name)

    def role_symbol(self, role: str):
        return None if role == self._role else self._kb.role_symbol(role)


class TestKernelRejectsEachCheck(unittest.TestCase):
    # each check of the kernel rejects a certificate forged to fail it (todo 123: until 2026-12-12 these
    # checks were in the kernel, but no test made a certificate that only they reject)

    def verdicts(self, text, which, variants):
        found = [v for cert, v in check_during_run(text, variants) if which(cert)]
        self.assertTrue(found, 'no such step')
        verdicts = found[0]
        self.assertIsNone(verdicts.pop('as is'))
        return verdicts

    def assert_rejected(self, verdicts, fragments):
        self.assertEqual(sorted(verdicts), sorted(fragments))
        for name, fragment in fragments.items():
            self.assertIsNotNone(verdicts[name], f'the kernel accepts the wrong step "{name}"')
            self.assertIn(fragment, verdicts[name], name)

    def test_assume_block(self):
        def variants(cert, kb):
            if cert.kind != 'impl-intro':
                return {}
            return {'a let block': block_with(cert, mode_str='let'),
                    'two assumptions': block_with(cert, mode_args=[token('A'), token('A')]),
                    'unknown rule': dataclasses.replace(cert, kind='no-such-rule')}
        text = 'load propositional\nprop A, B\nuse A implies B\nassume A\n    B\ntrue'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'impl-intro', variants),
                             {'a let block': 'not an `assume` or `case` block',
                              'two assumptions': 'not an `assume` or `case` block',
                              'unknown rule': 'unknown block rule'})

    def test_let_block(self):
        def variants(cert, kb):
            if cert.kind != 'forall-intro':
                return {}
            return {'an assume block': block_with(cert, mode_str='assume'),
                    'no names': block_with(cert, let_names=[]),
                    'not new': block_with(cert, let_names=['P'])}
        text = 'load logic\nprop P\narity P 1\nconst P\nuse P $y\nlet x\n    P x\ntrue'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'forall-intro', variants),
                             {'an assume block': 'not a `let` block', 'no names': 'without its names',
                              'not new': '`P` was not new'})

    def test_let_of_a_variable_fixed_outside(self):
        # `$y` is fixed by the enclosing `assume P $y`: a `let` of it would turn the one `$y` into "for all y"
        # (the evaluator refuses `let $y` there, only a forged certificate gets it to the kernel)
        def variants(cert, kb):
            if cert.kind != 'forall-intro':
                return {}
            return {'fixed outside': block_with(cert, let_names=['$y'])}
        text = 'load logic\nprop P\narity P 1\nconst P\nuse P $z\nassume P $y\n    let x\n        P x\n    forall x (P x)\ntrue'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'forall-intro', variants),
                             {'fixed outside': '`$y` was not new'})

    def test_pick_block(self):
        def variants(cert, kb):
            if cert.kind != 'exists-elim':
                return {}
            block = cert.block
            implication = next(f for f in block.parent.all_theory() if kurt.is_implication(f.expr))
            return {'a let block': block_with(cert, mode_str='let'),
                    'no source': block_with(cert, pick_source=None),
                    'witness not new': block_with(cert, mode_args=[token('Q')]),
                    'source not known': block_with(cert, pick_source=outside_copy(block.pick_source, kb)),
                    'not an existential': block_with(cert, pick_source=implication),
                    'other fact': block_with(cert, pick_fact=implication)}
        text = 'load logic\nprop P, Q\narity P 1\nconst P, Q\nuse ∃ $x P $x\nuse P $y implies Q\npick c with P c\n    Q\nQ'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'exists-elim', variants),
                             {'a let block': 'not a `pick` block', 'no source': 'not a `pick` block',
                              'witness not new': 'was not new in the `pick` block',
                              'source not known': 'existential fact is not in the theory',
                              'not an existential': 'not an existential',
                              'other fact': 'about the witness is not'})

    def test_case_elimination(self):
        def variants(cert, kb):
            if cert.kind != 'case-elim':
                return {}
            return {'rule data': dataclasses.replace(cert, expr=cert.goal),
                    'unknown fact': dataclasses.replace(cert, facts=[cert.facts[0], outside_copy(cert.facts[1], kb), *cert.facts[2:]]),
                    'no facts': dataclasses.replace(cert, facts=[]),
                    'no disjunction first': dataclasses.replace(cert, facts=cert.facts[1:] + cert.facts[:1]),
                    'no implication': dataclasses.replace(cert, facts=[cert.facts[0], cert.facts[0], *cert.facts[2:]])}
        text = '\n'.join(['load propositional', 'prop A, B, C, G', 'use A or B or C',
                          'use A implies G', 'use B implies G', 'use C implies G', 'G'])
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'case-elim', variants),
                             {'rule data': 'unexpected rule-instantiation data', 'unknown fact': 'case fact is not in the theory',
                              'no facts': 'no disjunction', 'no disjunction first': 'not a disjunction',
                              'no implication': 'not an implication'})

    def test_calc_fact(self):
        def variants(cert, kb):
            if cert.kind != 'calc-fact':
                return {}
            return {'unknown fact': dataclasses.replace(cert, rule=outside_copy(cert.rule, kb))}
        text = 'load number\ncalc on\nconst x\nuse x = (-5) * 5\nx = -25'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'calc-fact', variants),
                             {'unknown fact': 'the fact is not in the theory'})

    def test_rule_facts_and_form(self):
        def variants(cert, kb):
            if cert.kind != 'rule':
                return {}
            fact = fact_named(kb, 'A')
            return {'unknown fact': dataclasses.replace(cert, facts=[outside_copy(f, kb) for f in cert.facts]),
                    'unknown form': dataclasses.replace(cert, form='backwards'),
                    'a fact with a premise': dataclasses.replace(cert, form='fact', facts=[fact])}
        text = 'prop A, B\nuse A implies B\nuse A\nB'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'rule', variants),
                             {'unknown fact': 'a fact is not in the theory', 'unknown form': 'unknown form',
                              'a fact with a premise': 'a fact has no premise'})

    def test_no_ellipsis_as_a_value(self):
        def variants(cert, kb):
            if cert.kind != 'rule' or not cert.values:
                return {}
            v = value_named(cert, kb, 'c')
            return {'ellipsis': dataclasses.replace(cert, values={**cert.values, v: token(kurt.ELLIPSIS_SYMBOL)})}
        text = 'prop P\narity P 1\nconst P, c\nuse P $x\nP c'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'rule', variants),
                             {'ellipsis': 'which is no term'})

    def test_fresh_variables_of_a_forall_premise(self):
        # (the step of `test_premise_variable_stays_generic`: the premise `∀ $x (R $x $T)`, stripped with a fresh name)
        def variants(cert, kb):
            if cert.kind != 'rule' or not cert.premise_fresh:
                return {}
            (e,) = cert.premise_fresh
            return {'named twice': dataclasses.replace(cert, fact_fresh=[(e,)]),
                    'in the goal': dataclasses.replace(cert, goal=token(e)),
                    'with a value': dataclasses.replace(cert, values={**cert.values, e: token('c')})}
        text = '\n'.join(['load logic', 'prop R, Q', 'arity R 2', 'const R, Q, c',
                          'use (forall $x (R $x $T)) implies Q', 'use R $a c', 'Q'])
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'rule' and bool(c.premise_fresh), variants),
                             {'named twice': 'named twice', 'in the goal': 'occur in the goal or a fact',
                              'with a value': 'got a value'})

    def test_computed_part_of_the_premise(self):
        # `calc on`: the premise `1 < 2` is computed, not a fact -- a certificate that computes `2 < 1` instead is rejected
        def variants(cert, kb):
            if cert.kind != 'rule' or not cert.calc:
                return {}
            op, a, b = cert.calc[0]
            return {'false': dataclasses.replace(cert, calc=[[op, b, a]])}
        text = 'load number\ncalc on\nprop Q\nuse 1 < 2 implies Q\nQ'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'rule' and bool(c.calc), variants),
                             {'false': 'computed by the calculator does not hold'})

    def test_no_role_of_negation_or_universal(self):
        # `not-intro` needs the negation, `forall-intro` the universal quantifier: without the role, no result
        def variants(cert, kb):
            if cert.kind not in ('not-intro', 'forall-intro'):
                return {}
            role = 'negation' if cert.kind == 'not-intro' else 'universal'
            return {'no role': block_with(cert, parent=WithoutRole(cert.block.parent, role))}
        text = 'load logic\nprop A\nuse A implies false\nassume A\n    false\nnot A'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'not-intro', variants),
                             {'no role': 'no symbol has the role of the negation'})
        text = 'load logic\nprop P\narity P 1\nconst P\nuse P $y\nlet x\n    P x\ntrue'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'forall-intro', variants),
                             {'no role': 'no symbol has the role of the universal quantifier'})

    def test_witness_of_a_smaller_sort(self):
        # a witness of `∃ x` over all objects is not a set: the block may not use it as one
        def variants(cert, kb):
            if cert.kind != 'exists-elim':
                return {}
            witness, sort = cert.block.mode_args[0].value, cert.block.pos_sort
            return {'a set': block_with(cert, pos_sort=lambda s, p: 'set' if s == witness else sort(s, p))}
        text = 'load set\nprop P, Q\narity P 1\nconst P, Q\nuse ∃ $x P $x\nuse P $y implies Q\npick c with P c\n    Q\nQ'
        self.assert_rejected(self.verdicts(text, lambda c: c.kind == 'exists-elim', variants),
                             {'a set': 'the witness `c` has the sort `set`'})

    def test_let_skips_a_statement_variable(self):
        # the search refuses `let A` of a statement (a TypeError), the kernel skips it: a `let A, x` block
        # gives `∀ x P x`, with no quantifier over `A`
        def variants(cert, kb):
            if cert.kind != 'forall-intro':
                return {}
            block = cert.block
            return {'with A': block_with(cert, mode_args=[token('A'), *block.mode_args], let_names=['A', *block.let_names])}
        text = 'load logic\nprop P, A\nvar A\narity P 1\nconst P\nuse P $y\nlet x\n    P x\ntrue'
        self.assertEqual(self.verdicts(text, lambda c: c.kind == 'forall-intro', variants), {'with A': None})


def kernel_env_after(text: str) -> 'kurt.KernelEnv':
    # the knowledge base at the last step of `text`, as the kernel reads it
    found = []
    check_during_run(text, lambda cert, kb: found.append(kb) or {})
    return kurt.KernelEnv(found[-1])


class TestKernelHelpersRefuse(unittest.TestCase):
    # the kernel's helpers, called directly where no forged certificate reaches them (todo 123): the
    # defensive branches (no expression at all) and the cases that only a forged value could make

    @classmethod
    def setUpClass(cls):
        cls.kb = kernel_env_after('load set\nprop A, B, C\nvar A, B, C\nnotation P_\nprop P_ 0\nvar real x\nvar g, z\n'
                                  'const D\nset D\nvar f\nset f(_)\nnotation _⊛_ 50 50\nvar _⊛_\ntrue')
        forall = cls.kb.role_symbol('universal')
        assert forall is not None
        cls.forall = forall

    def test_no_expression(self):
        kb, e = self.kb, cast(kurt.Expr, 5)     # no token, no list: what no parser makes
        for name, call in [('k_free', lambda: kurt.k_free(e, kb)), ('k_constants', lambda: kurt.k_constants(e, kb)),
                           ('k_replace', lambda: kurt.k_replace(e, 'x', token('D'), kb)),
                           ('k_evaluate', lambda: kurt.k_evaluate(e, kb)),
                           ('k_instantiate', lambda: kurt.k_instantiate(e, {}, {}, kb, scopes={}))]:
            with self.subTest(name), self.assertRaisesRegex(kurt.KernelReject, 'unexpected expression'):
                call()
        self.assertIsNone(kurt.k_reading(e, kb))

    def test_bound_name_known_only_by_its_sort(self):
        # a condition without the mark of its bound variable (the parser marks every condition it reads, so
        # only one the kernel builds is like this): `y` is known only by `real y`, no constant, no operator
        kb = kernel_env_after('load set\nconst A\nset A\nreal y\ntrue')
        self.assertFalse(kb.is_const('y') or kb.is_var('y'))
        self.assertEqual(kurt.k_bound([token('∈'), token('y'), token('A')], kb), 'y')

    def test_a_question_with_keywords_is_not_remembered(self):
        # the kernel asks its environment with positional arguments only, so those answers are remembered;
        # one with keywords is passed on each time
        calls = []
        def ask(s, *, level=0):
            calls.append((s, level))
            return level
        env = kurt.KernelEnv(self.kb)
        self.assertEqual([env._call('ask', ask, 'x', level=1) for _ in range(2)], [1, 1])
        self.assertEqual(calls, [('x', 1), ('x', 1)])

    def test_instantiate_finds_the_scopes_itself(self):
        P = lambda t: [token('P'), t]
        self.assertEqual(kurt.k_instantiate(P(token('x')), {'x': token('D')}, {}, self.kb), P(token('D')))

    def test_evaluate_sub(self):
        kb, P = self.kb, lambda t: [token('P'), t]
        sub = lambda x, t, A: [token(kurt.SUB_SYMBOL), token(x), token(t), A]
        self.assertEqual(kurt.k_evaluate(sub('x', 'D', token('A')), kb), sub('x', 'D', token('A')))     # `%A` still unknown: stays
        with self.assertRaisesRegex(kurt.KernelReject, 'does not have the sort `real` of `x`'):
            kurt.k_evaluate(sub('x', 'D', P(token('x'))), kb)
        with self.assertRaisesRegex(kurt.KernelReject, 'no mapping object whose values have the sort `set`'):
            kurt.k_evaluate(sub('f', 'g', P(token('f'))), kb)
        with self.assertRaisesRegex(kurt.KernelReject, 'contains its bound variable `z`'):
            kurt.k_evaluate([token(self.forall), sub('g', 'z', P(token('z'))), P(token('z'))], kb)

    def test_relativized_binder_of_no_sort(self):
        # `x` (a number) may range over a smaller sort only: `g` ranges over everything
        with self.assertRaisesRegex(kurt.KernelReject, r"has the sort \['real'\], its value `g` of everything"):
            kurt.k_instance([token(self.forall), token('x'), [token('P'), token('x')]], {'x': token('g')}, {}, self.kb, relativizable={'x'})

    def test_value_sorts_and_kinds(self):
        kb = self.kb
        self.assertEqual(kurt.k_value_sorts([token(kurt.SUB_SYMBOL), token('g'), token('D'), token('x')], kb), {'real'})
        self.assertEqual(kurt.k_value_sorts([token('_⊛_'), token('D'), token('D')], kb), set())     # an operator variable
        self.assertEqual(kurt.k_value_sorts(kurt.Token('STRING', 'a'), kb), set())
        self.assertTrue(kurt.k_is_statement(kurt.Token('TODO', 'todo'), kb))
        self.assertFalse(kurt.k_has_kind('x', token('_⊛_'), kb))        # an operator is no term

    def test_not_the_rule_of_binary_or_elimination(self):
        implies = lambda premise: [token(kurt.IMPL_SYMBOL), [token(kurt.AND_SYMBOL), *premise], token('C')]
        disjunction = lambda a, b: [token(kurt.OR_SYMBOL), a, b]
        for name, premise in [('two parts', [token('A'), token('B')]),
                              ('no disjunction', [token('A'), token('B'), token('C')]),
                              ('no statement variables', [disjunction([token('P'), token('x')], token('B')), token('A'), token('B')]),
                              ('the same variable', [disjunction(token('A'), token('A')), token('A'), token('B')])]:
            with self.subTest(name):
                self.assertFalse(kurt.k_is_binary_or_elim_rule(implies(premise), self.kb))

    def test_reading_of_a_condition_that_binds_nothing(self):
        kb, forall = self.kb, self.forall
        bad = [token(forall), [token('_in_'), token('D'), token('D')], token('A')]
        self.assertIsNone(kurt.k_reading(bad, kb))
        self.assertIsNone(kurt.k_reading([token(forall), token('y'), bad], kb))
        self.assertIsNone(kurt.k_reading([token(kurt.AND_SYMBOL), token('A'), bad], kb))
        self.assertIsNone(kurt.k_reading_changes(kb, kb, bad, token('A')))      # (the other checks report it)

    def test_stripped_names_stop_at_no_universal(self):
        rule = next(c for c, _ in check_during_run('load logic\nprop A, B\nuse A implies B\nuse A\nB', lambda c, kb: {}) if c.kind == 'rule')
        forged = dataclasses.replace(rule, form='impl', expr=[token(kurt.IMPL_SYMBOL), token('A'), token('B')], premise_fresh=['n1'])
        self.assertEqual(kurt.k_stripped_names(forged, self.kb), ({}, {}))

    def test_overload_with_no_fitting_profile(self):
        kb = copy.deepcopy(kurt.initial_kb)
        with contextlib.redirect_stdout(io.StringIO()):
            kurt.load_file('complex.kurt', kb)
        env = kurt.KernelEnv(kb)
        # arguments of no known sort fit no profile: the greatest
        self.assertEqual(kurt.k_overload_result('_+_', [token('zz'), token('zz')], env.pos_sorts('_+_', 0), env), 'complex')

    def test_a_block_result_that_binds_another_variable(self):
        found = {}
        def variants(cert, kb):
            if cert.kind == 'exists-elim':
                forall = kb.role_symbol('universal')
                assert forall is not None
                found['verdict'] = kurt.k_reading_changes(kurt.KernelEnv(cert.block), kurt.KernelEnv(cert.block.parent),
                                                          [token(forall), token('y'), [token('P'), token('y')]], token('Q'))
            return {}
        check_during_run('load set\nnotation P_\nprop P_ 0\nconst Q\nprop Q\nuse ∃ $x P $x\nuse P $y implies Q\npick c with P c\n    Q\nQ', variants)
        self.assertIn('would bind another variable outside the block', found['verdict'])

    def test_value_of_a_variable_with_a_sort_of_its_values(self):
        # `set h(_)`: the value of `h` in a step must be a mapping object whose values are sets, `k` is none
        def variants(cert, kb):
            if cert.kind != 'rule':
                return {}
            return {f'k for {v}': dataclasses.replace(cert, values={**cert.values, v: token('k')})
                    for v in cert.values if kb.value_sorts(v)}
        text = ('load set\nvar A, h, x\nset h\nset h(_)\nvar Y\nset Y\nuse ∃ Y (Y = h(x))\n'
                'const g, k\nset g, k\nset g(_)\n∃ Y (Y = g(x))')
        verdicts = self.verdicts_of(text, variants)
        self.assertTrue(verdicts)
        for name, verdict in verdicts.items():
            self.assertIn('is no mapping object whose values have the sort `set`', verdict or '', name)

    def verdicts_of(self, text, variants):
        found = {}
        for _, verdicts in check_during_run(text, variants):
            verdicts.pop('as is')
            found.update(verdicts)
        return found


class TestKernelErrorStops(unittest.TestCase):
    # a step the kernel rejects doesn't count, also inside `expect`
    def run_rejecting(self, text):
        verify = kurt.kernel_verify
        kurt.kernel_verify = lambda cert, kb: 'rejected for the test'
        try:
            run_with_certificates(text)
        finally:
            kurt.kernel_verify = verify

    def test_kernel_error_stops_the_file(self):
        with self.assertRaises(kurt.KernelError) as e:
            self.run_rejecting('prop A\nuse A\nA and A')
        self.assertIn('rejected for the test', e.exception.msg)
        self.assertEqual(e.exception.kind, 'KernelError')

    def test_a_crash_of_the_kernel_is_a_rejection(self):
        def crash(cert, kb):
            raise ValueError('a bug in the kernel')
        verify = kurt.kernel_verify
        kurt.kernel_verify = crash
        try:
            with self.assertRaises(kurt.KernelError) as e:
                run_with_certificates('prop A\nuse A\nA and A')
        finally:
            kurt.kernel_verify = verify
        self.assertIn('the kernel failed: ValueError: a bug in the kernel', e.exception.msg)

    def test_expect_does_not_catch_it(self):
        with self.assertRaises(kurt.KurtException) as e:
            self.run_rejecting('prop A\nuse A\nexpect "ProofError"\n    A and A')
        self.assertIn('KernelError', e.exception.msg)


if __name__ == '__main__':
    unittest.main()
