# Kurt soundness notes

**Scope.** This is not a formal soundness proof of Kurt. It is a working
audit: for each rule Kurt actually implements, what property it is supposed
to guarantee, where in `kurt.py` that's enforced, how well-tested that
enforcement is, and — where I found one — a bug that was fixed while
writing this. Read together with `proofs/soundness/`, which holds the
adversarial regression tests this audit produced: proof attempts that
*should* be rejected (or, for the false-rejection bug below, should now be
*accepted*), kept as permanent regression tests via the normal
`tests/test_kurt_proofs.py` discovery.

The goal this serves: "if Kurt says a proof is fine, it must be fine."
Everything below is about *soundness* (never accepting an invalid proof),
not completeness (finding every valid one) — the performance/multi-hop
items in `dev/todo-claude.md` (in git history) are a different, lower-stakes concern by
comparison.

## 0. The most severe bug found in this whole audit: `forall-elim` could prove any two things equal

**Found while working on `set.kurt`, but has nothing to do with `set.kurt`
at all.** `load logic, equality` — nothing else, no other theory involved —
let `f = g` be derived for two freshly-declared, completely unrelated
constants, no premise connecting them whatsoever:

    load logic, equality
    const f, g
    f = g          ; used to succeed! ("Proof checked.")

This is about as bad as a soundness bug gets: `logic.kurt` + `equality.kurt`
is very likely the single most common theory combination in the entire
ecosystem (nearly every other theory loads one or both, directly or
transitively), so this wasn't a corner case — any proof anywhere using
`forall`-quantified facts alongside equality reasoning was at risk.

### 0.1 Mechanism

`forall-elim`'s own axiom is `(forall $x %A) implies (sub $x $a %A)`.
Deriving `f = g` via this axiom:

1. **The conclusion decomposes degenerately.** Matching the conclusion
   `sub $x $a %A` against the goal `f = g` uses `generate_all_combinations`'s
   "single-hole decomposition" search, which tries *every* node of the goal
   as a candidate hole — including, for any expression, the trivial "the
   hole is one whole side" decomposition. One such decomposition gives
   `%A := ($x = g)` and `$a := f` (replace the `f` leaf with the hole,
   keep `g`) — perfectly legal on its own; `sub`-based decomposition is
   *supposed* to explore exactly this space, and needs to for legitimate
   proofs.
2. **forall-elim's own premise gets stripped of meaning.** To apply
   forall-elim, its own antecedent — `forall $x %A` — must be satisfied.
   `impl_elim` strips that outer `forall`, since the standard way to
   satisfy "I need a universally-quantified fact" is "show `%A` holds for a
   fresh, arbitrary `$x`" (this is `remove_outer_forall_quantifiers`,
   applied here to forall-elim's *own* defining antecedent). With `%A`
   already bound (from step 1) to `$x = g`, the premise search now just
   needs to establish **`$x = g`** — for the fresh `$x` that's supposed to
   mean "any value whatsoever".
3. **The fresh eigenvariable gets resolved anyway.** Nothing prevented that
   `$x` from being unified straight to the concrete value `g` while
   searching the theory for a match — here, against "equal-intro"'s
   `$a = $a` (which forces `$x` and `g` to be the same thing). A variable
   that's supposed to mean "true no matter what this is" instead got
   treated as an ordinary, freely-assignable unification variable — which
   is exactly what "for all x" must *not* permit. That's the actual bug:
   not the decomposition (needed elsewhere), not the premise-stripping
   (needed elsewhere) — the missing piece was that the **eigenvariable
   introduced specifically to stand for "an arbitrary instance" was never
   protected from being resolved to a specific one** during the search for
   that instance.

The same defect independently broke a genuine proof that had nothing to do
with equality at all: `proofs/mafi1/01-two-equal-sets.kurt` (a real
distributive-law proof, `A∩(B∪C) = (A∩B)∪(A∩C)`) turned out to have been
passing *only* because of this exact bug — several steps silently jumped
straight from `x ∈ (A∩B)` to `x ∈ (A∩B)∪(A∩C)` via the same "eigenvariable
resolved to a lucky concrete value" mechanism, which would just as happily
have "proven" membership in that union from membership in *any* unrelated
set. Fixing the underlying bug correctly rejected that shortcut; the proof
needed (and now has) the actually-missing `or-intro` steps to reach the
same true conclusion soundly. See §0.3.

### 0.2 The fix

`impl_elim`'s premise-handling now tracks which variable(s) were freshly
introduced specifically to stand in for a stripped-off `forall` in the
*premise* it's trying to satisfy, and blocks them (`State.block_as_domain`)
before searching the theory for that premise. Blocking as *domain* only
(not `block_always`, which would also block them as *range*) is
deliberate: it stops the eigenvariable from being *assigned* a concrete
value, while still allowing a genuinely matching fact's *own* variable to
be unified onto it — which is exactly how the legitimate case (matching one
generic/fresh instance against another) keeps working.

Getting this right took two attempts:

- **First attempt (wrong): reuse `remove_outer_forall_quantifiers`
  independently on the premise and the conclusion.** This generated a
  fresh name for the premise's own copy of `$x`, but `%A` is an opaque
  schema token that doesn't literally *contain* `$x` — so the rename was a
  no-op, and the conclusion's separately-extracted, *never-renamed* `$x`
  was the one that actually ended up inside whatever `%A` matched. Blocking
  the (unused) fresh name from the premise-only rename blocked nothing
  real; the bug reproduced unchanged.
- **Second attempt (also wrong, closer): rename the premise's `$x` and
  apply the same substitution to the conclusion via `apply_subst`.**
  `apply_subst` is (correctly, for ordinary substitution) capture-avoiding:
  it refuses to substitute into a binder's own binder slot. But `sub` is
  itself registered as a binder, and forall-elim's conclusion is
  `sub $x $a %A` — so `apply_subst` refused to rename `$x` sitting right in
  `sub`'s own binder position, again leaving premise and conclusion
  referring to two different variables for what must be the same one.
- **Working fix: a dedicated helper, `strip_premise_with_synced_conclusion`**,
  that strips the premise's outer foralls and renames *both* the premise
  and the conclusion together using a **pure structural replacement**
  (`replace_token_value`) rather than `apply_subst` — safe here
  specifically because the name being replaced is always a synthetic,
  globally-unique one (from `rename_all_vars`'s own counter), so there's no
  capture risk to avoid in the first place. `impl_elim` then blocks exactly
  the resulting fresh name(s) before the premise search.

One more subtlety: the *conclusion* can independently have its own outer
forall(s) unrelated to the premise's (e.g. `induction`'s premise is
`and`-headed, but its conclusion is `forall $n in Nat (...)`) — those still
need stripping too, just via the plain (fresh-var-discarding)
`remove_outer_forall_quantifiers`, since they get resolved by unifying
against the real goal, not by a premise search, so this specific danger
doesn't apply to them.

### 0.3 Verification

- Confirmed the bug reproduces with the *original*, untouched code (before
  any change this session), with nothing but `load logic, equality` — ruling
  out any chance this was introduced by other work this session.
- After the fix, ran the *entire* proof suite and manually inspected every
  regression: two genuine proofs initially broke
  (`proofs/linear-algebra/injective2.kurt`,
  `proofs/mafi1/01-two-equal-sets.kurt`) — traced both to confirm they were
  passing *only* via this same unsound shortcut, not a false positive in
  the fix. `injective2.kurt` needed no content change (a missing
  independent-conclusion-stripping case in the fix itself, see above);
  `01-two-equal-sets.kurt` needed real, additional `or-intro` steps that
  the original proof had been silently skipping.
- Regression tests: `proofs/soundness/forall-elim-cannot-prove-arbitrary-equality.kurt`
  (the minimal reproduction, now correctly rejected) and
  `proofs/soundness/forall-elim-still-works-legitimately.kurt` (confirms the
  fix doesn't overcorrect into breaking genuine `forall`-instantiation).
- Adversarially retried the same exploit shape against several other theory
  combinations (`numbers`+`logic`, `modal`+`logic`, bare `logic`+`equality`
  with different constant names) — all correctly rejected post-fix.

## 0b. A second, narrower instance of the same eigenvariable class of bug: `impl_elim`'s `is_iff` direct-match path

Found while investigating a much narrower-looking report ("a declared-but-
unconstrained `var` can get treated as a statement anyway"), which turned out
to be a *symptom* of a second, independent case of exactly the same
underlying mistake as §0: a variable that's supposed to mean "this
specific, if arbitrary, value" gets unified away to whatever value makes
some unrelated axiom fire, instead of being required to hold as literally
stated.

### 0b.1 Mechanism

Minimal reproduction, `load propositional` alone:

    var a
    prop C
    a iff C

This "derives" `a iff C` — for two symbols with *no axiom whatsoever*
connecting them — citing `"not-not"` (`%A iff (not (not %A))`) as the
reason. The same thing happens with `%A iff C` written directly (no `var`
involved at all), confirming the `var`/inference-of-statement-places angle was
just how the bug was first noticed, not the actual cause.

`impl_elim`'s handling of an `iff`-shaped theory fact (`elif is_iff
(formula_expr):`) tries three things: rewrite as `LHS implies RHS` and
recurse, rewrite as `RHS implies LHS` and recurse, and — the "third
attempt" — unify the goal directly against the *whole*, unstripped `iff`
fact (`unify_exprs_with_patterns([(expr, formula_expr)], s, kb)`), meant to
catch a goal that's a direct restatement of the stored fact. The first two
attempts recurse into the plain-implication branch of `impl_elim`, which
*does* protect itself: right before matching a conclusion, it computes
`free_bound_vars(expr, kb)` (on `expr` *after* `derive_expr`'s own
rename-to-a-fresh-internal-name step) and blocks those names as domain —
exactly the "this variable must not be assigned a value, only unified onto
by a candidate's own pattern variable" protection from §0. The third
attempt, though, unifies `expr` directly using the caller's `s` completely
unchanged — it never adds this blocking at all. So `a` (renamed internally
to some fresh `$$NN`/`%%NN` name by `derive_expr`, per whatever `is_bool`
says about it — irrelevant to the bug itself) is a genuinely free variable
at that point, and nothing stops the third attempt from binding it
straight to `not (not C)`, satisfying `not-not`'s shape for *some* value of
`a` that was never asserted to hold, rather than for whatever `a` actually,
specifically is.

Why the caller (`eval_qed`, or `eval_expression` for a bare top-level
statement) can't fix this from the outside by pre-computing a blocked
`State`: `derive_expr` renames the goal to a *fresh* internal name on
*every call* (`rename_all_vars`'s counters are global and monotonic, not
content-addressed), so a caller that blocks the goal's free variables
*before* calling `derive_expr` is blocking a name that no longer appears
anywhere in the expression being matched by the time matching happens —
harmless, but completely inert. This is why the plain-implication branch
recomputes its own blocking internally, from the already-renamed `expr`,
instead of trusting whatever the caller passed in; the `is_iff` third
attempt just never got the same treatment.

### 0b.2 The fix

Added the identical blocking computation immediately before the third
attempt's `unify_exprs_with_patterns` call, unioned with whatever the
caller already had blocked (mirrors the plain-implication branch exactly,
just applied one branch earlier). No changes needed to `eval_qed`,
`eval_expression`, or the `var` heuristic inferring statement places that first
surfaced this — that heuristic (auto-inferring an unconstrained, not-yet-
used symbol as a statement the first time it appears at a statement place)
turned out to be intentional, load-bearing behavior relied on by several
existing proofs (e.g. `proofs/natural-deduction/and-sym.kurt`, which
declares `var a, b` and relies on exactly this inference instead of
`%`-prefixed schema variables) — confirmed by trying to tighten it first
(requiring `not kb.is_var(s)`) and watching four legitimate proofs break.
The real bug was never "a `var` symbol shouldn't be inferred a statement" —
it was "whatever a bare statement's own free variable turns out to be, it
must not be unifiable away during that statement's own derivation," which
is a property of `impl_elim`, not of the heuristic inferring statement places.

### 0b.3 Verification

- Confirmed via `git stash` that the minimal reproduction above succeeds
  (wrongly) on the code from before this fix, and is correctly rejected
  after.
- Checked every other `sym`-declared operator in the shipped theories
  (`=`, `≠`, `or`, `+`, `*`) for an axiom of the same exploitable shape
  ("bare variable on one side, that same variable wrapped in something on
  the other") — `not-not` is the only one that currently has it, but the
  fix is general (protects the `is_iff` branch for any `iff`-shaped fact,
  present or future), not a patch against this one axiom.
- Verified legitimate `iff` reasoning is unaffected: `not (not P)` still
  derives from `P` via `not-not`, and a goal with no free variables of its
  own (e.g. `P iff (not (not P))` for a plain constant statement `P`) still
  matches the third attempt directly, since blocking an empty set of
  variables is a no-op.
- Ran the full test suite (95/95) after the fix, including
  `and-sym.kurt` and every other `var`-as-implicit-schema-variable proof.
- Regression test: `proofs/soundness/iff-third-attempt-blocks-eigenvariable.kurt`.

## 1. What's genuinely hard-coded

`derive_expr`/`eval_expression` implement four rules directly in Python,
not as removable `use` axioms: `top-intro` (`true` is always derivable),
`impl-elim`/modus ponens (search `kb.all_theory()` for a matching
implication), `and-intro` (split/join conjunctions), and `not-intro`/
`impl-intro` as the effect of closing an `assume` block (§2). These are
simple enough that their correctness rests mostly on `impl_elim`'s
unification being correct (§3) rather than on rule-specific side
conditions.

`src/kurt/theories/minimal.kurt` (never loadable — it is the core, which every
file starts with; `load minimal` is refused) used to describe two *additional* hard-coded rules,
`"restatement"` (`$A implies $A`) and a generalized `"impl-intro"` schema,
that turned out not to exist: a bare `A implies A` does not derive from
nothing. Fixed by rewriting `minimal.kurt`'s inference-rules section to
describe only what's real, with an explicit note about what was removed
and why (see `dev/todo-claude.md`, in git history). This was a documentation bug, not a
soundness one — but a wrong description of the trust boundary is exactly
the kind of thing that erodes confidence in what "if Kurt says it's fine"
actually covers, so it's included here.

## 2. Block-closing rules: `assume`/`let`/`pick`

These three (plus `case`, identical to `assume`) are where natural
deduction's classic soundness side-conditions live, and where I spent most
of the audit. All three are implemented in `eval_done` (§9 of
`kurt-ref.md` covers the user-facing behavior).

**`assume`/`case` → impl-intro / not-intro.** Assuming `P`, deriving `Q`,
gives `P implies Q`; deriving `false` additionally gives `not P`. No fresh
individual is introduced, so the interesting side condition (below) rarely
bites for plain `assume` — but it shares the same closing code path as
`let`/`pick`, so it's covered by the same check.

**`let` → forall-intro.** The classic side condition: generalizing over a
fresh constant `x` is only sound if `x` does not occur free in anything
still assumed outside the block — otherwise you've "proven" `forall x,
P(x)` when really you only showed it for whichever `x` happens to satisfy
the outer assumption, not for an arbitrary one.

**`pick` → exists-elim.** The dual condition: given `exists x, P(x)`, you
may name a witness and reason from `P(witness)`, but the witness (and
anything else local to that reasoning) must not appear in whatever you
conclude — otherwise the conclusion secretly depends on which witness you
happened to pick, defeating the point of not needing to know that.

**How it's enforced.** Both conditions reduce to the same check in
`eval_done`, after the mode-specific rule fires: `not_allowed` is computed
as "every constant registered at this level, except vocabulary symbols
(§2.1) and anything that's also a variable on the parent level", and
`contains(expr, not_allowed, kb_parent)` rejects the close if any of them
appear free (not bound) in the outgoing conclusion. `contains` is bound-
variable-aware — it stops "seeing" a symbol once it's inside a binder that
quantifies it (`x` inside `forall x (...)`) — which is what lets `let`
reuse the same constant name as the resulting `forall`'s bound variable
without `x` itself tripping the check. `pick` additionally has its own,
earlier, `pick`-specific version of the same check (`kb.const` filtered the
same way) before this shared one even runs. A symbol that a `def` of the
block defined is never allowed in the result, vocabulary symbol or not
(`no_defined_symbol`, since 2026-10-27, §8.51).

Verified with adversarial tests (`proofs/soundness/`):
- `forall-intro-rejects-leaked-constant.kurt` — a `const helper` declared
  inside `let x`, referenced in the conclusion, correctly rejected.
- `exists-elim-rejects-leaked-constant.kurt` — same, for `pick`.

### 2.1 Bug found and fixed: vocabulary symbols were wrongly scoped

The check above uses `kb.const` — every symbol *first registered as a
constant at this level* — as its starting point for "must not leak". But a
symbol only gets explicitly classified when it's actually *used* in an
expression (declaring `prop P`/`arity P 1` alone doesn't register it; the
first `use`/claim that mentions `P` does) — so if a predicate, function, or
plain statement (a proposition) happens to be used for the very first time
*inside* a `let`/`pick` block, it was being registered as a constant of
*that level*, indistinguishable from a genuinely fresh individual like
`let`'s own bound variable or a bystander `const`. The check then wrongly
forbade it from appearing in the conclusion at all — rejecting perfectly
valid proofs like:

    load logic
    prop P
    arity P 1
    let x
        use P x
        P x
    ; forall x P x -- REJECTED before the fix, just because `P` was first
    ; used here, even though nothing about it depends on `x`'s freshness

This is a false-*rejection* bug (over-conservative), not a soundness hole —
but it directly undermines "let/pick are usable for real proofs", and it
was found by exactly the adversarial-testing process this audit is doing,
so it's recorded here rather than filed separately.

**Fix:** added `KnowledgeBase.is_vocabulary_symbol(s)` — true if `s` has
arity > 0, is a declared operator (`infix`/`prefix`/`postfix`/`brackets`),
is a `binder`, or is declared `prop` — and excluded vocabulary symbols from
`not_allowed` in both the shared check and `pick`'s own earlier one.

**Why this doesn't reopen the hole it's excluding from:** the thing that
actually must not leak is the block's *own* fresh individual(s) (`let`'s
bound variable, `pick`'s witness) — and those remain fully protected
regardless of this exemption, because `contains`'s bound-variable exclusion
(not the vocabulary exemption) is what correctly keeps them scoped to their
own binder. The exemption only affects *other*, incidental symbols a proof
happens to mention for the first time inside the block. And even in the
most permissive remaining case — a function/operator symbol *invented*
fresh inside the block (e.g. `arity f 1` declared inside `let x`, then used
and escaped) — nothing is actually smuggled out: `pop_level` (unlike
`merge_and_pop`, used for `load`) does not merge syntax tables into the
parent at all, so `f`'s `arity` declaration is gone the moment the block
closes; only the already-fully-parsed formula survives, as plain data. I
did not find a way to turn that into an accepted false proof; see
`proofs/soundness/forall-intro-vocabulary-not-scoped.kurt` and
`exists-elim-vocabulary-not-scoped.kurt` for the confirming regression
tests (these must now *pass*, unlike the two leak tests above).

(Historical: since 2026-10-09 the quantifiers come with logic.kurt again, declared
with `builtin forall universal, exists existential`; without `load logic`, `forall`
is an ordinary word -- see §8.30. The paragraph describes the state in between.)

**Update, since fixed: `forall`/`exists` are now hard-coded syntax, not just
`logic.kurt` declarations.** The wrinkle above used to read "`let`'s
forall-wrapping always uses the literal symbol `forall`, regardless of
whether the current theory has declared it a `binder`" — which turned out
to be much worse than a footgun once actually tested. `theory_append`/
`show_append` (every formula ever stored) and `all_theory()` (every
derivation search) already unconditionally special-case any expression
headed by the literal symbol `forall`, via `remove_outer_forall_quantifiers`
— completely independent of `let`, and independent of whether `forall` is
declared a `binder` anywhere. Without that declaration, the bare word
`forall` still parses (as an ordinary, flatly space-applied symbol) but
produces the wrong shape, and the very first formula mentioning it crashed
with a raw, uncaught `AssertionError` — reachable with nothing more than
`use forall x A x` and no `load logic`, no `let` involved at all.

**Fixed two ways:** (1) `forall`/`exists`'s syntax (arity, `binder`, prop
signature) is now declared directly in `initial_kb`
(`kurt.py`) and documented in `minimal.kurt`, exactly like `and`/`implies`'s
syntax already was. The `∀`/`∃` aliases later moved to `logic.kurt`, together with their
*axioms* (`forall-elim`, `exists-intro`). This means `let`/`use
forall ...`/etc. all work correctly with no `load` at all now — and, as a
side effect, forall-elim already happens "for free" via the always-on
auto-stripping (§1), without needing `logic.kurt`'s axiom. (2) Independent
of that, `remove_outer_forall_quantifiers` and `all_theory()`'s analogous
check no longer `assert` the expected shape — they raise a clean
`KurtException` if it's ever wrong, as defense in depth in case this
invariant is broken some other way in the future.

This surfaced one more thing worth recording. At the time, `sub` (the other hard-coded
`binder`) was only added to `.used`, without either a constant or variable role. Copying that
pattern suppressed `_add_new_symbols`'s normal "first use becomes `const`" fallback and broke
definitions whose right side contained `forall`. The immediate fix explicitly registered
`forall`/`exists` as constants. The 2026-10-08 declaration audit made the invariant general:
every `binder`, including `sub`, implies `const`, because its fixed scoping behavior cannot
belong to a variable operator.

### 2.2 Bug found and fixed: an explicitly-`forall`-quantified statement variable lost its classification as one

Found while investigating the "mixed statement/term variables in one
`let`" question below. `remove_outer_forall_quantifiers` strips an outer
`forall` at storage time and replaces its bound variable with a fresh
internal name (`new_var_name()`, `$$NN`) — but it did this unconditionally,
even when the bound variable was a `%`-prefixed *statement* schema variable,
which needs a fresh *statement variable* name instead (`new_bool_var_name()`, `%%NN`) to
stay recognized as one afterwards. `rename_all_vars_rec`'s own
binder-handling branch, a few lines below in the same file, already gets
this right (`if kb.is_bool(var): new_var = new_bool_var_name() ...`) — the
two code paths had simply drifted apart.

This is not just a cosmetic mismatch: `impl_elim`'s case for a bare
statement-variable premise (matching a *whole* conclusion unconditionally, see
§6 below) is gated on `is_bool_var_token`, which checks exactly this
classification. So an axiom written with an explicit `forall %A (...)` — a
natural, idiomatic way to quantify over a whole proposition — silently
stopped being usable via that mechanism the moment it was stored, a false
rejection. Confirmed by direct inspection of the stored `simplified_expr`
(`forall %A (%A implies P)` stored `%A` as a term variable `$$NN` before the
fix, a statement variable `%%NN` after) and by a real derivation that only succeeded
after the fix: `proofs/soundness/forall-quantified-boolean-var-classification.kurt`.
Fixed by making `remove_outer_forall_quantifiers` check `kb.is_bool(bound_var)`
the same way `rename_all_vars_rec` already does.

## 3. Capture-avoiding substitution

The `sub $x $a %A` operator, and everything built on it (`forall-elim`,
`exists-intro`, `equal-elim`, ...), depends on substitution never letting a
free variable get captured by a binder it substitutes into — the other
classical soundness pitfall, e.g. naively substituting `$x := y` into
`forall y (P $x y)` must not silently become `forall y (P y y)`.

This is covered by `capture_avoiding_replace` (and `trigger_sub`, which
routes through it), with focused unit tests
(`tests/test_sub_walk_capture.py`) that hit the exact textbook scenario:
`test_avoids_capture_by_alpha_renaming` substitutes `$x := $y` into
`forall $y (P $x $y)` and asserts the bound `$y` gets alpha-renamed rather
than capturing the substituted one; `test_no_alpha_needed_when_binder_not_in_FV_t`
and `test_nested_binders_alpha_only_where_needed` check the mechanism
doesn't rename *unnecessarily* either (which would just be noise, not a
soundness issue, but worth having pinned down); `test_sub_respects_binder_hygiene`
and `test_no_sub_below_binder_of_x` round it out.

**Now also confirmed end-to-end, not just at the unit level.**
`proofs/soundness/capture-avoidance-blocks-unsound-instantiation.kurt`
tries the classic textbook counterexample through a real derivation: from
`forall x (exists y (not (x = y)))`, naively substituting the outer `x`
with the *same name* as the inner bound `y` would "derive" `exists y (not
(y = y))` — something different from itself, never true. Confirmed
rejected. Its companion, `capture-avoidance-safe-instantiation.kurt`,
checks the *same* premise still lets a genuinely safe instantiation
through (substituting `x` with a fresh, unrelated constant) — confirming
the first file's rejection is really about capture, not some unrelated
limitation silently blocking that whole shape of derivation.

### 3.1 Bug found and fixed: `def`'s new-symbol scan was blind to bound variables

The `def-with-forall-in-rhs.kurt` note in §2.1 mentioned that `extract_by_condition`
(used by `def`'s "exactly one new constant on the LHS, zero new symbols on the
RHS" check) has no bound-variable awareness at all, and only "works" because
idiomatic Kurt always uses `$`-prefixed variables in bound positions (`$x`,
`$y`, ...), which are unconditionally classified as variables by prefix alone
regardless of scope. Investigated properly this time (task from `dev/todo-claude.md` (in git history),
the mirror-image of the already-fixed RHS-forall/exists issue): a plain,
non-prefixed bound variable is affected on **both** sides, in two different
directions.

- **RHS false rejection**: `def p iff forall x Q x` (bound `x`, no `$`) was
  wrongly rejected — `x` was reported as a disallowed "new symbol" on the RHS,
  even though it's just as validly scoped as `$x` would be. Merely an
  annoyance (over-restrictive, not unsound) but a real ergonomic gap; fixed.
- **LHS misdiagnosis** (the more concerning direction, since it's a false
  *accept*, not a false reject): `def (forall x true) iff true` was silently
  accepted, with `x` — a bound variable, scoped only to that `forall` — logged
  as "defining `x`", i.e. `def`'s own validation believed it was introducing a
  new global constant named `x`. Checked whether this actually leaks anything:
  it doesn't — `kb.is_const('x')` and `kb.is_var('x')` are both `False`
  afterwards, because `theory_append`'s real storage pipeline
  (`remove_outer_forall_quantifiers` + `rename_all_vars`) scopes `x` correctly
  regardless of what `eval_def`'s separate check believed, and nothing reads
  `eval_def`'s returned "new constant" name except the log line. So this was a
  misleading diagnostic, not an exploitable soundness hole — but still worth
  fixing, since a check whose entire job is "identify the one new symbol"
  should not be fooled by a symbol that isn't new at all.

Both fixed together by making `extract_by_condition` bound-variable-aware,
mirroring the existing `contains` helper (§2 above): it now takes `kb` and
tracks `bound_vars` through any `is_binder`-headed subexpression, excluding
them from candidacy exactly like `contains` already excludes them from its
symbol search. Regression tests:
`proofs/soundness/def-bound-var-not-new-symbol.kurt` (RHS false-rejection
fixed) and `proofs/soundness/def-lhs-bound-var-rejected.kurt` (LHS
misdiagnosis: now correctly rejected instead of silently mislabeled).

### 3.2 Checked: fresh internal names can't collide with a user-typed variable

`new_var_name()`/`new_bool_var_name()` — used by `rename_all_vars_rec` (§2.2,
§3 above) and `remove_outer_forall_quantifiers` to generate the fresh names
that back every renamed free/bound variable — hand out names like `$$07`/
`%%07`, reasoning (per the comment at their definition) that "the `$$`
ensures that it is not a kurt variable that the user can define". This
invariant matters: if a user could ever type a variable whose name
coincided with a live counter value, it would silently alias an internal
substitution variable, which is exactly the kind of thing capture-avoidance
(§3) is supposed to prevent.

This was flagged in `dev/todo-claude.md` (in git history) as *unverified* — and, on first pass,
wrongly claimed to be a real gap ("a user *can* type a variable named
literally `$$foo`"). Checked properly this time: the lexer's `SYMBOL`
pattern (the `scanner` regex in `kurt.py`) is `[$%@]?[A-Za-z][A-Za-z0-9]*` —
at most **one** leading `$`/`%`/`@`, immediately followed by a letter. A
doubled prefix like `$$foo`/`%%foo` cannot match that (or any other
branch); it falls through to the lexer's catch-all `ERROR` group and raises
a `ScanError` before parsing even begins — confirmed directly (`var
$$foo` → `ScanError: scanning error while scanning \`$\``). So no source
text a user writes can ever lex into a token that collides with a generated
name: the invariant holds **by construction** (grammar-level), not merely
by convention as the original comment implied. No code change was needed.
Locked in by `proofs/soundness/dollar-dollar-prefix-unparseable.kurt`.

### 3.3 Bug found and fixed: `equal_expr` was blind to alpha-equivalence

Resolves `dev/todo.md`'s open question, "check whether we need a version of
`equal_expr` that allows bounded renaming" — yes, confirmed with a real
failing proof, not just a theoretical worry.

`equal_expr` (used by `pick`'s existential-match check, the no-op-restatement
shortcut, the `sub`-decomposition search, and the core unifier's fast-path)
used to be pure token-by-token structural equality, with no notion of
alpha-equivalence at all. This broke `pick`/exists-elim outright whenever the
existential's body contained *another* quantifier: `rename_all_vars` renames
*every* bound variable (not just the outermost) to a fresh internal name at
storage time, so `exists x (forall y (R x y))`'s stored `simplified_expr`
becomes `exists $$05 (forall $$06 (R $$05 $$06))`. `eval_pick` substitutes
the witness for `$$05` and compares the result against the user's own
literally-typed fact — `forall $$06 (R c $$06)` was never going to
structurally match the user's `forall y (R c y))`, even though they're the
same formula. Confirmed directly: `pick c with forall y (R c y)` (given
`exists x (forall y (R x y))`) raised `ProofError: can not find an
existential formula that matches the \`pick\`` before the fix.

Fixed by making `equal_expr` genuinely alpha-equivalence-aware: it now takes
`kb` and threads a pair of bound-variable correspondence maps through the
comparison (`equal_expr_alpha`), extending the map whenever both sides are
headed by the same `is_binder` symbol. Only bound-variable *name* tokens get
this leniency — constants, schema variables (`%A`/`$x` used as free
placeholders, not as a binder's own name), and operators still require exact
literal identity, so this can never make two genuinely different formulas
compare equal (verified: different predicates, different quantifier kinds, a
free variable vs. a same-named bound one, and shadowing all still behave
correctly — see `tests/test_equal_expr_alpha.py`). All 5 call sites updated
to pass `kb`. Regression: `proofs/soundness/pick-with-nested-quantifier.kurt`
(now succeeds) and its companion `pick-nested-quantifier-still-rejects-wrong-fact.kurt`
(a genuinely wrong fact is still rejected).

### 3.4 Bug found and fixed: `pick` crashed (not just failed) inside `expect`

Found while writing the regression test above — unrelated to the
`equal_expr` fix itself, but uncovered by it. Wrapping a *failing* `pick` in
`expect "ProofError"` crashed the whole interpreter with an uncaught
`AssertionError: BUG: we should be one level up`, instead of `expect`
either catching it cleanly or failing normally (its documented behavior for
cases it can't observe, `kurt-ref.md` §9.6).

Root cause: unlike `let`/`assume`/`case`, which push their level in
`eval_keyword_expression` *before* calling anything that could raise,
`pick`'s level is pushed *inside* `eval_pick` itself, only after checking a
matching existential exists — so `eval_pick` can raise (the ordinary "no
matching existential" `ProofError`) before ever opening a level.
`eval_keyword_expression`'s `'pick'` branch caught any failure and
unconditionally called `kb.pop_level()` to clean up — correct if `eval_pick`
failed *after* opening its level, wrong if it never opened one: that pop
instead discarded the *caller's* own already-open level (`expect`'s, in this
case), corrupting the level stack and crashing on the next `pop_level` call.
Fixed by only popping when `eval_pick` actually pushed a level (comparing
`kb.level` before/after the call). Regression:
`proofs/soundness/expect-pick-no-crash.kurt`.

## 4. Const/var exclusivity

Once a symbol is `const` or `var` on a level, it can't become the other —
checked in `add_const`/`add_var` (`EvalError` either direction). This is
what structurally prevents a more exotic version of the §2 leak: you can't
`let x` (which requires `x` to be a genuinely new symbol) using a name
that's already been used anywhere as an ordinary variable or constant, so a
fresh individual can never quietly alias something already meaningful
elsewhere. Already covered by existing regression tests
(`proofs/debug/const-const.kurt`, `const-var.kurt`, `var-const.kurt`,
`var-level-const.kurt`) — no new tests needed here.

### 4.1 Bug found and fixed: `arity`/`binder` didn't check the ancestor chain

Found while investigating `dev/todo-claude.md`'s (in git history) "file-local variables /
explicit theory export" gap — specifically, checking whether loading two
unrelated theories that happen to redeclare the same symbol name could
cause anything worse than an ugly namespace clash. It could: not an
accepted-false-proof (I didn't find a way to turn this into one — old
formulas remain self-consistent data regardless of a symbol's arity
changing later), but a genuine, silent data-loss inconsistency.

Every `add_*` "already declared" guard is supposed to check the *whole*
ancestor chain, the same way the corresponding `is_infix`/`is_const`/
`bool_sig`/etc. lookups already do (confirmed by reading all of them:
`add_prefix`, `add_infix`, `add_postfix`, `add_var`, `add_const`,
`add_alias`, `add_bool`, `add_flat`, `add_sym`, `add_chain` all correctly go
through an ancestor-aware helper). `add_arity` and `add_binder` didn't —
they checked `fun in self.arity` / `self.arity[fun]` directly, which only
sees the *current* level's own dict. This bit in exactly the case ancestor
chains exist for: `load` opens a fresh child ("sandbox") level per file,
whose own `arity` dict starts empty. Loading two *separate* files that each
declare a *different* arity for the same symbol name — `arity P 1` in one,
`arity P 2` in the other — silently succeeded, with the second value
silently overwriting the first the moment its level merged back in (no
error at all, confirmed directly: `kb.arity` ended up `{'P': 2}`, with no
trace `P` was ever `1`). The *same* redeclaration within one file correctly
raises `EvalError: arity of symbol \`P\` has been already set to 1` — so
behavior depended entirely on how a theory author happened to split
declarations across files, an inconsistency in its own right regardless of
the silent-overwrite risk.

The reverse direction also turned up a genuine false rejection: `add_binder`
declaring a symbol as a binding operator *inside a nested block*
(`sandbox`/`assume`/`let`/...) whose arity was declared on an *ancestor*
level wrongly raised "before declaring symbol as variable binding, you must
set its arity", even though the arity genuinely was set — just not in the
current level's own dict.

Fixed by adding a proper ancestor-aware `is_arity_set` (mirroring
`is_infix`/`is_const`/etc.) and using it (plus the already-ancestor-aware
`get_arity`) in both `add_arity` and `add_binder` instead of raw dict
access. Regression tests:
`proofs/soundness/arity-redeclaration-across-load-rejected.kurt` (the
silent-overwrite direction, now correctly rejected) and
`binder-sees-ancestor-arity.kurt` (the false-rejection direction, now
correctly accepted).

## 5. Guard against silently losing these checks

Several of the checks above (and plenty of internal invariants elsewhere:
occurs-checks, level-stack bookkeeping, ...) are plain Python `assert`s
(`BUG:` messages) rather than `raise KurtException` — appropriate, since
they're "can't happen" invariants, not user-facing errors. But `python
-O`/`-OO` strips all `assert`s at compile time, which would silently
disable them. `main()` now refuses to run at all under `-O`/`-OO`
(`if not __debug__: ... sys.exit(1)`), so this can't happen unnoticed.

## 6. Open questions, not resolved here

- **Mixed statement/term variables in one `let` list** (`let x, %A`) —
  **now investigated and resolved**, though not the way `dev/todo.md`'s framing
  ("check that the quantification either applies to statement or term
  vars, but not both") expected. `eval_done`'s forall-wrapping loop does skip
  wrapping conditions where `is_bool_var_token` is true, but this turns out
  to make **no difference to soundness either way**: a bare, top-level `use
  %A implies P` (no `let` at all) already lets `P` be derived completely
  unconditionally, since `%A` freely unifies with anything — even the most
  extreme case, a bare `use %A` with no implication at all, immediately
  makes *any* statement derivable. This is an inherent property of
  `%`-prefixed schema variables in `use` statements generally (by the same
  logic that makes `use $A implies $A "restatement"` a valid schema: a
  `%`/`$`-prefixed symbol in a `use` axiom means "for any value of this
  symbol", so `use %A` literally asserts "every proposition is true" — a
  false premise from which anything classically follows). `let`'s specific
  skip-wrapping behavior for statement variables was confirmed, by direct
  comparison, not to add or remove any exploitability beyond what a bare
  `use %A implies ...` already has on its own — `let %A`'s role in any such
  exploit is incidental, not causal. See §2.2 above for a real, unrelated
  bug this investigation *did* turn up (an explicitly `forall`-quantified
  statement variable losing its classification as one when stored) — now
  fixed. What remained was a **design/documentation question**, not a
  soundness bug: should Kurt warn a theory author who writes a `use`/`def`
  axiom that's just a bare (or nearly bare) `%`/`$`-prefixed variable, since
  it's easy to write one by accident without realizing how strong a claim it
  makes? Resolved as a **warning, not an error** — `bare_bool_schema_axiom_warning`
  (called from `eval_use`, so it covers `def` too, since `eval_def` delegates
  to it) prints a `Warning:` to stderr for the obvious shapes: a bare `use
  %A`; `use %A implies X` (or `def d iff %A`) where the bare variable doesn't
  reappear on the other side. It deliberately does not reject — an axiom
  shaped like this is occasionally written on purpose (much like `use false`
  is allowed outright) — and it deliberately only pattern-matches these
  specific shapes rather than trying to decide in general whether an
  arbitrary formula is a tautology (undecidable/intractable for arbitrary
  user-declared connectives). Confirmed against all of `propositional.kurt`/`logic.kurt`'s
  real axioms that none of them false-positive (e.g. `%A implies %A or %B`
  "or-intro" doesn't warn, since `%A` reappears in the conclusion — the
  premise still has to be matched against something you actually derived,
  unlike the trap shapes above). See `tests/test_bare_bool_schema_warning.py`
  for the unit-level cases and `doc/kurt-ref.md` §6.2 for the user-facing
  description.

  **Caveat: `iff`/`=` are recognized by literal symbol name, not by
  semantics.** `bare_bool_schema_axiom_warning` checks `op == IMPL_SYMBOL`/
  `op in (EQUAL_SYMBOL, IFF_SYMBOL)` — plain Python string comparison against
  the hardcoded names `'implies'`/`'='`/`'iff'`. This is not new: `eval_def`'s
  own dispatch (§3.1) already recognizes `def`'s `=`/`iff` the same
  name-based way, and `iff` itself is not hardcoded at all — it's declared
  via `infix iff ...` in `propositional.kurt`, like any user symbol. So if a theory
  ever repurposed the *name* `iff` for an operator unrelated to logical
  equivalence, this warning would still fire (or stay silent) based on that
  name match alone. Not a soundness problem — the warning never blocks
  anything, so the worst case is a spurious or missing hint — but worth
  knowing if a warning ever looks wrong: check what `iff` actually means in
  that theory first.

  **Considered and rejected for now: a user-extensible `avoid PATTERN, ...`
  keyword**, so a theory author could register additional warning shapes
  instead of only the ones hardcoded above. The blocker isn't syntax, it's
  semantics: the actual danger condition — "does this schema variable fail
  to reappear elsewhere in the formula" — is a negative-occurrence check,
  not an ordinary structural pattern match. A naive `avoid %A implies %B`
  declaration matched via Kurt's existing unification would also flag
  legitimate axioms like `%A implies %A or %B` ("or-intro"), since plain
  pattern-matching can't express "as long as %A doesn't occur here". Even a
  wildcard-based notation (`avoid %A iff _, _ iff %A`, with `_` meaning "any
  expression") doesn't sidestep this: for it to be correct, `_` would have to
  mean "any expression *not containing* the other named variable in this
  pattern" rather than the ordinary Prolog-style "matches literally
  anything" — which is exactly the same negative-occurrence primitive again,
  just spelled with underscore syntax. Building this properly would mean
  exposing something like `contains`/`State.occurs` (currently internal
  Python helpers, §2 and §3) as a genuine Kurt-level primitive with new
  matcher semantics, not reusing the existing pattern-matcher as-is — a
  real, if self-contained, language feature, not a quick extension of the
  current warning. Filed as an idea, not implemented.
- **`case` exhaustiveness** — nothing checks that a sequence of `case`
  blocks actually covers a real disjunction before the implicit `or-elim`
  step; a missing case just means the final combining claim fails to
  derive (a completeness gap, not a soundness one, since or-elim itself
  still requires the real `%A or %B` axiom to be in scope) — mentioned for
  completeness, not because it looks dangerous.
- ~~**`equal-elim`-driven substitution can't replace a multi-argument chunk of
  a `flat` operator's argument list**~~ — **fixed, see §8.2.** Original diagnosis:
  Found while writing a real test proof for `number.kurt`'s factorial
  recursion (`proofs/arithmetic/factorial-recursion.kurt`): chaining a
  *second* application of "factorial-step" (to go on from `1! = 1` to prove
  `2! = 2`) reliably failed to substitute `1! = 1 * 1` into `2 * 1!`.
  Traced it precisely (adding temporary instrumentation to `impl_elim` and
  inspecting every candidate decomposition tried): the target
  `2! = 1 * 1 * 2` is stored as a genuinely flat, 3-argument node
  `[*, 1, 1, 2]` — `flatten_all` throws away the grouping that would say
  "the first two of these three came from one sub-expression, `1 * 1`".
  `all_single_hole_decompositions` (which `equal-elim`'s matching relies on
  to find a substitution site) only ever replaces *one syntactic node* per
  decomposition — there is no addressable node in `[*, 1, 1, 2]` that
  corresponds to "elements 0 and 1 together", so no decomposition can ever
  represent "substitute `1 * 1` back in for `1!`" once the expression has
  already been flattened. Confirmed this only bites when the *substituted
  value* is itself a multi-argument expression under the *same* flat
  operator as its context (a single-argument/bare-literal RHS, like
  `factorial-base`'s `0! = 1`, works fine at any depth).
  This is exactly `dev/todo.md`'s own "allow multiple replacement in one step
  (is that possible?)" item, previously listed as blocked on "needs a
  concrete motivating example before it's clear whether it's worth the
  complexity" (see `dev/todo-claude.md`, in git history) — this factorial-chaining proof *is*
  that concrete example now. Still a completeness gap, not a soundness
  one (it can only make a true goal harder to reach in one step, never a
  false one derivable), and still not fixed here: a real fix means
  `all_single_hole_decompositions` (or a sibling) trying every *subset* of
  a flat node's arguments as a candidate hole, not just every single node —
  a genuine, non-trivial feature (combinatorial cost per flat node, same
  family of concern as the O(n^k) performance items in `dev/todo-claude.md`, in git history),
  not a bug fix, so deliberately left as a documented, well-understood gap
  with a real motivating test case rather than attempted under this pass.
- **`set-comprehension` (and any other axiom matched via `sub`-decomposition)
  couldn't match a substitution body with zero occurrences of the bound
  variable — found and fixed.** Minimal repro: `load set` / `const x` /
  `x ∈ { $a | false } ≡ false` failed to derive even though it's true by
  definition — substituting anything for `$a` into a body (`false`) that
  never mentions `$a` in the first place obviously still gives `false`.
  Root cause, traced directly in `generate_all_combinations`: the
  decomposition mechanism (`all_single_hole_decompositions`) only ever
  proposes a candidate `%A` by picking one *existing* node of the concrete
  expression and replacing it with the substitution marker `$x` — every
  candidate it can produce therefore has *exactly one* occurrence of `$x`.
  It structurally cannot propose "zero occurrences, `%A` equals the
  expression verbatim, `$a` is unconstrained" — that shape was simply never
  tried, in the same family as (but distinct from) the flat-operator gap
  above: both are cases where a real, sound decomposition exists but the
  enumeration strategy can't reach it. Fixed by adding exactly that
  candidate: after the per-node loop, also yield `(expr_a, expr)` unchanged
  (still checked against `bound_var_safe`, for consistency, though it's
  vacuously safe here since nothing is actually substituted in this
  branch) — whatever the caller had already pinned `$a` to (or `None`, if
  nothing had) is carried through, since the equation holds for *any* value
  of `$a` once `%A` doesn't mention `$x` at all. Confirmed via `git stash`
  that the minimal repro fails before the fix and succeeds after, and that
  the two known, *separate* lambda-calculus gaps (identity function,
  currying — `proofs/lambda-calculus/known-gaps.kurt`, since removed together with `lambda-calculus.kurt`) are unaffected: those
  fail for a different reason (an alpha-renamed bound variable occupying
  `%A`'s assigned value isn't recognized as *the* substitution site, since
  its name doesn't match the sub-marker's own freshly-renamed name — a
  bound-variable-identity problem, not a missing decomposition candidate).
  This also restores behavior an old, still-present test file
  (`tests/test_generate_all_combinations.py`'s `old_examples`) already expected
  before an earlier "allow only one subterm to be replaced, much more
  efficient" simplification silently dropped it; the *other* difference
  between `old_examples` and today's behavior (multi-occurrence
  decompositions, replacing more than one identical node at once) was a
  deliberate performance simplification, not a bug, and is not restored.
  Regression coverage: `tests/test_generate_all_combinations.py` and
  `tests/test_generate_all_combinations.py` (unit-level, exact candidate
  sets) and `proofs/set-theory/power-set-membership.kurt`'s new
  empty-set-case lines (proof-level, the original motivating example).

## 7. Selective export (`load`'s `local` labels)

Resolves the design question raised alongside "file-local variables /
explicit theory export" in `dev/todo-claude.md` (in git history): what exactly should a `load`ed
file make visible? Implemented as: a `use`/`def` axiom or a proved
(`show`/`proof`/`qed`) theorem is exported exactly when it carries a label
that isn't marked `local` (`EXPR local "label"`, a new low-binding-power
continuation registered directly on `initial_kb` — see `local_led`); an
unlabelled fact defaults to *not* exported, same as an explicitly `local`
one. A symbol is exported when some exported fact's free symbols
(`free_symbols`, mirroring `contains`'s bound-variable-aware traversal)
mention it, or (since 0.9, todo 28) when the file declares it at its top
level without `local` (`KnowledgeBase.vocabulary`) -- except a symbol whose
`def` is `local`, which stays with its definition (below). See
`doc/kurt-ref.md`'s `load` section for the user-facing description.

**Soundness-relevant guarantee, not just an encapsulation nicety:** a
`def`'s two halves (the symbol, and the fact defining what it means) can
never be silently split by export filtering. If a `local`-marked `def`'s
symbol is still needed by some other, exported fact in the same file,
`merge_and_pop` raises a clear `EvalError` naming the symbol rather than
either (a) silently promoting the `local` marking away (which would leak
something the author explicitly asked to keep private) or (b) silently
letting the symbol travel with no definition attached (which would leave
it meaningless — an opaque symbol with a stated arity/type but no axiom
relating it to anything — downstream, with no warning that anything is
missing).

**Two bugs found and fixed while implementing this, both about what
"a fact's free symbols" has to include beyond the obvious:**

1. **Aliases never occur in a formula.** `alias ¬ not` means axioms are
   written with the canonical name (`not`), so `¬` itself is never a "free
   symbol" of any fact — the first version of the closure computation
   missed this, so `¬` silently lost its alias status on export even
   though `not` (its target) survived. Confirmed by a real failure:
   `proofs/natural-deduction/neg-forall.kurt` (`load logic` → `propositional`,
   writes `¬P(x)`) misparsed as soon as this closure ran. Fixed by
   iterating alias membership to a fixed point: any alias whose target is
   already exported gets pulled in too.
2. **Custom brackets parse into a synthetic combined token**
   (`{lbracket}$$${rbracket}`, e.g. `{$$$}`), but the pair's own
   `const`/`nud`/`lbp` entries are keyed by the *raw* bracket characters —
   so checking only "does the synthetic name occur in an exported fact"
   correctly finds that the pair is needed, but doesn't by itself preserve
   the raw-character-keyed entries that actually make it parse. Fixed by
   pulling the raw `lbracket`/`rbracket` characters into the exported-symbol
   set whenever their synthetic combined name is found. Exercised for real
   by `set.kurt`'s `{ ... | ... }`/`[ ... ]` (loaded by
   `proofs/mafi1/01-two-equal-sets.kurt`), and directly regression-tested
   for the alias case in
   `proofs/soundness/load-export-alias-of-exported-symbol-survives.kurt`.

**Retrofitting note:** every shipped theory needed auditing for this
change, since an unlabelled `use`/`def` (previously always exported)
silently stops being exported. `propositional.kurt`/`logic.kurt`/`equality.kurt`
were already fully labelled. `number.kurt` (previously all ~50 rules
unlabelled), `set.kurt` (one unlabelled rule), and `modal.kurt` (5 of 6
unlabelled) were retrofitted with labels. `natural.kurt` turned out to
have been silently broken independently of this feature — see the next
paragraph — and was rewritten while fixing it. Confirmed via an explicit
audit (grep every `use`/`def` across `src/kurt/theories/`, cross-check
against every `load` site in `proofs/`/`keywords/`) that no currently
passing test relied on anything that stopped being exported.

**A genuinely separate, pre-existing bug found along the way, unrelated to
this feature:** `natural.kurt`'s `def Nat = {0, 1, 2, ...}` never actually
worked. Three independent problems stacked up: (1) the lexer greedily
merged adjacent "standard operator" punctuation, so `...}` (no space)
lexed as one token, `'...}'`, swallowing the closing brace — the resulting
unclosed bracket left the parser permanently waiting for more input, which
silently swallowed the *entire rest of the file* with no error at all,
because `read_eval_loop` just breaks out of its loop on EOF while still
"waiting for a continuation"; (2) even with correct tokenization, `,` and
`...` aren't classified as constants anywhere, so `def`'s right-hand-side
check (`extract_by_condition`) rejected them as disallowed "new symbols";
(3) `natural.kurt` never `load`ed `set.kurt` (needed for `in`/`∈`, which
the file's own commented-out "alternative" definition already used) and
declared its own `+` with a binding power (10) weaker than `in`'s (25),
so `$n+1 in Nat` would have parsed as `$n + (1 in Nat)` even if everything
else had worked. None of this was ever caught because `natural.kurt` isn't
`load`ed by anything in `proofs/`/`keywords/` — nothing ever exercised it.
Rewritten to declare `Nat` as a plain `const`, `load set`, and use a
correctly-binding `+`; regression coverage in `proofs/soundness/`
(`load-export-*.kurt`) and confirmed by direct standalone loading.

**Update: the lexer bug (1) is now fixed at the root, not just documented.**
Bracket characters (`{`/`}`/`[`/`]`) shared a single greedy multi-character
regex alternative with all the other "standard operator" punctuation
(`.`, `:`, `=`, `+`, ...); pulled them out into their own always-single-char
alternative instead, exactly matching how `(`/`)` were already handled
(`scanner`'s "symbols 2" vs. "symbols 4" — see the comment there). Confirmed
`{0, 1, 2, ...}` now lexes correctly with no workaround space, and that
genuinely multi-char operators untouched by this change (`<=`, `>=`, `!=`,
...) still merge as before. This closes the "known gap" that used to be in
`doc/kurt-ref.md` §11 and the matching `dev/todo-claude.md` (in git history) item. Regression:
`proofs/soundness/bracket-adjacency-lexes-correctly.kurt`.

### 7.0 One file declares a symbol (2026-10-06)

A theory's laws hold for every term written with its operators: number.kurt (formerly
arith.kurt) has `$a * $b = $b * $a` for all `$a`, `$b`. A structure that declares its own `+`,
`·` (field.kurt, and through it vectorspace.kurt and proofs/mafi1/matrices.kurt) used to be loadable together with it,
since two declarations of a symbol only had to not contradict each other (and `flat`, `sym`
missing on one side was fine) -- then numbers' laws applied to matrices, and `A · B = B · A`
would have been provable in a file that loaded both. Now each declaration (`infix`, `prefix`,
`postfix`, `arity`, `brackets`, `binder`, `flat`, `sym`) records the file it comes from
(`declare_origin`, `KnowledgeBase.declared_in`, exported with the symbol), and
`validate_against_loader` refuses a symbol declared by two different files; the same file
reached twice is one declaration. This is a check on what theories are combined, not a proof
that a theory is consistent. (tests/test_load_isolation.py)

A symbol bound to the calculator (`calc`) is exported even if no exported fact mentions it
(2026-10-06): the binding is an axiom about it, like `1 + 1 = 2`, and it travels with its
declarations, so the rule above sees it (matrix.kurt's `[ ]`, `det`, `transpose`).
(tests/test_export_bundle.py)

### 7.1 Bug found and fixed: a labelled bare/conjunction claim silently lost its label

Found while checking whether labelling was really uniform across every
statement kind, not just `use`/`show`/`def` (it's supposed to be — every
statement, keyworded or not, shares `check_expr_label`/`post_process`).
A bare claim (`Q "my-label"`, no `use`/`show`) does correctly carry its
label into the stored `Formula` — confirmed end-to-end, it exports
correctly. But a *conjunction* claim (`P and R "my-label"`, split into
per-conjunct derivation steps and recombined via "and-intro") did not: the
per-conjunct loop in `eval_expression` reused the same Python variable
name, `label`, for each intermediate sub-formula, setting it to `''` for
every conjunct — since this loop runs *before* the combined formula is
built from that same variable, the combined formula always ended up with
an empty label, silently discarding whatever the user wrote, regardless of
whether `local` was involved at all. Fixed by using a separate, clearly
book-ended empty string for the per-conjunct sub-formulas instead of
reassigning `label` itself. Also fixed a related but purely cosmetic gap
found in the same code path: a labelled bare claim's label never showed up
in the log line the way `use`/`show`'s do (embedded in the `reason`
string) — now consistent. Regression:
`proofs/soundness/load-export-bare-claim-label-survives.kurt` and
`load-export-conjunction-label-survives.kurt`.

### 7.2 Bug found and fixed: EOF mid-statement silently truncated the file

A much more severe, general version of the bracket-lexing bug above,
independent of the specific lexer cause: `read_eval_loop`'s file-reading
branch did `if not new_line: break` on EOF, with no check for whether a
statement was still incomplete (`continued == True` — waiting for more
input after a `StopIteration`, e.g. from a genuinely unclosed bracket,
nothing to do with the lexer bug's `...}` case specifically). Hitting EOF
in that state silently discarded the incomplete statement and returned
success — `Proof checked`, exit code 0, for a file whose real last
statement (and anything after the point where it went wrong) was never
actually read. This is precisely the failure mode the whole soundness
audit is about: Kurt reporting a proof fine when it wasn't actually all
checked. Fixed by raising a clear `ParseError` naming the approximate line
instead of breaking, whenever EOF is hit while still `continued`.
Regression: `proofs/soundness/eof-mid-statement-rejected.kurt`.

### 7.3 Bug found and fixed: syntax-only symbols silently dropped by the retrofit itself

Found by a fresh-eyes review pass over the docs, spot-checking `calc`'s
documented operator coverage against reality: `2 ^ 3` (after `load number`)
parsed as bare space-application, `[2, ^, 3]`, not an infix expression —
`^`'s own `notation _^_ 75 75` declaration had silently stopped surviving
`load number`. Root cause: every axiom in `number.kurt` that ever mentioned
`^` ("laws of exponents") was already commented out before selective
export existed, so once export was implemented, nothing exported ever
needed `^` — its syntax fell out of the closure entirely. This is exactly
the same shape of gap `!` (factorial) had, already fixed at the time with
a `0! = 1`-style axiom — but `^` was missed during that same retrofit
pass, because "does every *retrofitted* theory still parse the same way"
was never actually checked file-by-file, only "does the existing test
suite still pass" (§7's own retrofit note). A second, independent instance
of the same gap turned up in the same pass: `propositional.kurt`'s `invimplies`
(backwards implication, alias `⇐`) had full syntax (`infix`, `prop`,
`chain`, `alias`) but — unlike every other operator in that file — no
defining axiom relating it to `implies` at all; a pre-existing gap that
simply didn't matter before selective export (everything was
unconditionally exported regardless of axioms) but became a real,
observable break once it did.

Fixed both the same way: added a genuine, unconditionally-true axiom that
actually mentions the symbol (`$a ^ 1 = $a` for `^`, chosen over
`$a ^ 0 = 1` specifically to dodge the 0^0-undefined edge case; the
natural `(%A invimplies %B) iff (%B implies %A)` for `invimplies`).
Regression: `proofs/soundness/load-arith-power-syntax-survives.kurt` and
`load-prop-invimplies-syntax-and-def-survive.kurt`.

**Also added a general safeguard**, since "check whether every retrofitted
theory's syntax still works" is exactly the kind of thing that's easy to
forget to re-check by hand after some future edit:
`tests/test_theory_syntax_survives_load.py` declares every `infix`/
`prefix`/`postfix` symbol found in each shipped theory's own source text
and asserts each one survives that file's own `load` — confirmed this
would have caught both bugs above (reverting the two fixes reproduces
both failures). No symbol is exempted any more: set.kurt's `:` was only an
alias of `in`, and is now, with `→`, a part of the mixfix `_:_→_` (`f : A →
B`, read as `f ∈ map A B` by an `inline`); a second test checks that this
shape survives `load set` although no fact mentions it.

### 7.4 Bug found and fixed: a failed conditioned-quantifier goal crashed instead of raising `ProofError`

Found while assessing `natural.kurt`'s induction axiom for the first
time — it turned out nothing anywhere in the repo had ever loaded
`natural.kurt` outside its own self-check (0 files, confirmed by grep), so
its one real axiom had never actually been exercised end-to-end. Writing
a first real test of it (`P 0`, a step fact, then claiming `forall $n in
Nat P $n`) surfaced not a soundness problem with the axiom itself, but an
unrelated, general robustness bug with nothing specific to `natural.kurt`
or induction: **any** failed derivation of a *conditioned* quantifier goal
(`forall $x in Nat ...`, `forall $x>0 ...`, and the `exists` equivalents)
crashed with an internal `AssertionError` instead of a clean `ProofError`
— confirmed independently with `set.kurt`'s `in`, no `natural.kurt`
involved at all.

Root cause: `remove_outer_forall_quantifiers` desugars `forall $x (cond)
body` into `forall $x (cond implies body)` by synthesizing a plain
`Token(label='SYMBOL', value='implies')` with no `column` (defaults to
`None`). Harmless when derivation *succeeds* — the synthetic token is
purely internal and never shown to the user — but when derivation
*fails*, `get_column` (used to build the `ProofError`'s message) asserts
every token it walks down to has a real integer column, and hits this one
instead. Fixed by giving the synthetic `implies` token a column borrowed
from the condition it wraps (which does have one, since it came from real
source text). Regression:
`proofs/soundness/conditioned-quantifier-failure-does-not-crash.kurt`.
(Since §8.11, a condition isn't turned into an implication by the engine at
all, so the synthetic token is gone; the regression test stays.)

Once the crash was out of the way, `natural.kurt`'s induction axiom
itself checked out as functionally correct — `(P 0) and (forall $n in Nat
(P $n implies P ($n+1)))` derives `forall $n in Nat P $n` via one
`impl_elim` step, as expected. The ergonomic catch (not a bug): the base
case and step must be phrased as a single conjunction, not two separate
`use` facts, since `impl_elim` only does one hop and needs the whole
antecedent to match at once — the same single-hop limitation already
noted in §6.1, not something specific to this axiom.

### 7.5 Bug found and fixed: `modal.kurt`'s axioms only worked for two hardcoded propositions

Found while writing `modal.kurt`'s first-ever real test proofs (as
opposed to its one existing "usage," a pure load-mechanics smoke test
that never actually proved anything modal). Every axiom in the file
(`diamond-def`, `box-def`, `diamond-distrib-or`, `box-distrib-and`, `K`,
`T`) was written with plain symbols (`p`, `q`, `A`, `B`) instead of
`%`-prefixed schema variables, unlike every other axiom in every other
shipped theory. A `use` axiom's non-`%`-prefixed symbols aren't
wildcards — they're the literal declared constants — so every one of
these axioms only ever applied to the two specific propositions the file
itself happened to declare. Confirmed directly: with the un-prefixed
version, `use □(X ⇒ Y)` and `use □X` could never derive `□Y` for a
newly-declared `X`/`Y`; only the literal `□(p ⇒ q)` and `□p` could ever
derive `□q`. This is not a soundness bug — a false statement never
became provable — but it made the whole file close to useless for actual
reasoning: you could only ever apply `K` (or anything else in the file)
to two hardcoded atoms, never to a proposition you actually cared about.

Fixed by rewriting all six axioms with `%p`/`%q` (matching `propositional.kurt`'s
`%A`/`%B` convention), and removing the now-unneeded `prop A, B, p, q`
declaration — only `b`/`d` (the box/diamond operator symbols) are real
constants now. Regression: `proofs/modal-logic/*.kurt`, deliberately
using `X`/`Y` rather than the file's own `p`/`q` example symbols so they
would have caught this; confirmed by reverting the fix and re-running —
all three fail.

This section is historical. In October 2026 the shallow theory was removed after the minimal
core's pretty aliases moved into their owning theories. The replacement, now named `modal.kurt`,
represents formulas as sorted terms, so its variables are ordinary sorted schemata and
necessitation is soundly stated over the theoremhood judgment `⊢` (a statement).


### 7.6 Each file in a fresh context (2026-09-29)

A loaded file is checked on a copy of the core plus what it loads itself (`checked_exports`),
not in the loader's context. Its `ExportBundle` then meets the loader
(`validate_against_loader`). What that rests on: a proof in the loaded file used only the
file's own axioms and those of the files it loads, so it stays a proof when more axioms are
around -- except where a `def` was conservative only because its symbol was new. So a symbol
both sides know must be defined by the same `def` on both sides (or by none), and its
declarations must not contradict each other (they may be missing on one side: a later file may
bind a symbol to the calculator, or declare it `flat`). A cached export of a file is used only
while the file and the files it loaded have the same hash, and for the same `--strict`, trusted
paths and `.kurtc` setting. (`tests/test_load_isolation.py`,
`arity-redeclaration-across-load-rejected.kurt`)

## 8. Matcher changes for the `proofs-not-yet` backlog (2026-09-25)

Made while moving `gauss.kurt`, `solve-math-equation.kurt`, `chains.kurt`, … from
`proofs-not-yet/` into the test suite. All but §8.1 widen what the matcher *can find*; the
argument for each is why nothing false becomes findable.

### 8.1 Bug found and fixed: a `forall` inside a conjunctive premise never matched

Stored facts have their outer `forall`s removed (`KnowledgeBase`'s `simplified_expr`), and
`impl_elim` strips a premise that *is* a `forall` the same way, blocking the fresh variables
as eigenvariables (§0). But a `forall` that is only one *part* of a conjunctive premise —
"induction"'s step `∀ $n ∈ Nat (… ⇒ …)` next to the base case — was compared with its
quantifier still on, so it could never match a separately proven step (only a single fact
holding the whole conjunction worked). `match_all_theory` now strips such a part too and
blocks its fresh variables as domain, exactly as `impl_elim` does, so a specific instance
still can't stand in for the universal statement. Regression:
`proofs/soundness/forall-premise-in-conjunction-needs-generic-fact.kurt` (`Q c` does not
satisfy `forall $x (Q $x)`; `forall $y (Q $y)` does).

### 8.2 More decompositions for `sub $x $a %A`

`all_single_hole_decompositions` (the candidates for `%A` and `$a`) now also yields
(a) each group of two or more, but not all, arguments of a `flat` node as one hole (any
subset if `sym`, consecutive ranges otherwise), and (b) each subterm occurring more than once
(except a bound variable) as one hole at all its occurrences. Each candidate still satisfies
`expr == sub $x $a %A` up to flattening/sorting, which only use the declared associativity
and commutativity, and still goes through `bound_var_safe`. Candidates whose hole cuts into a
binder's condition (e.g. the `∈` of `∀ $k ∈ Nat`) are now skipped rather than raising an
`EvalError` from `free_bound_vars` (a pre-existing crash). Substitution results
(`trigger_sub`, `sub_holds`) are normalized again (`normalize_expr`) so that
e.g. `a + (b + c)` compares equal to the typed `a + b + c`. Regressions:
`proofs/debug/flat-group-rewrite.kurt`,
`proofs/natural-numbers/induction-several-occurrences.kurt`,
`proofs/debug/quantifier-condition-not-a-subterm.kurt`.

### 8.3 `equal_expr` compares the arguments of `sym` operators as a multiset

`symmetrize_all` sorts by `canonical_key`, which depends on bound variables' *names*, so two
alpha-equivalent terms could be sorted differently and compare unequal (this surfaced once
substitution results were re-sorted, §8.2). `equal_expr_alpha` now matches the arguments of a
`sym` operator as a multiset — sound, since the operator is declared commutative. `=` and
`iff` (`SYM_KEEP_ORDER`) keep comparing in order, as they are never sorted either.

### 8.4 `calc on` as an inference rule

With `calc on`: (a) a comparison of two numeric literals (`3 <= 4`) is proven "by calc" when
it holds, (b) a claim is proven from a fact when both compute to the same normal form
(`calculate_normalized`), and (c) substitution results are computed as well (§8.2). Each
step only replaces literal arithmetic by its value, so it preserves truth under the intended
meaning of the numerals and `+ - * / ^ < <= …`; like `calc` itself, it presumes these symbols
carry that meaning (`load number`). A false comparison (`2 = 3`) is simply not derivable.
Since 0.14 `calc on` is a declaration of the file (top level, once, not exported, no `calc off`):
it acts as a `use` of every true equation and comparison of numerals. These facts hold in the
model of the theories (the numbers), so a file that loads one with `calc on` and uses its
theorems can not derive their negation from the shared axioms -- that would make the loaded file
inconsistent already (doc/kurt-ref.md §10).

### 8.5 Bug found and fixed: declarations could change the meaning of packaged operators

`flat`, `sym` and `chain` are claims (associativity, commutativity, transitivity), but they
checked neither whether the operator was already used nor where it came from: after `load
numbers`, `sym -` made `a - b = b - a` derivable, and `chain ≠` generated the "transitivity"
`$a ≠ $b and $b ≠ $c implies $a ≠ $c`, which derives `a ≠ a` from the true facts `a ≠ b` and
`b ≠ a`. Now (a) `flat`/`sym` are rejected for an operator already used in a formula (like
`prop`/`brackets` already were), and (b) the symbols declared by a trusted theory file (packaged,
or via `-p`) are frozen (`KnowledgeBase.frozen`, filled in `load_file`; the core's symbols are
frozen in `initial_kb`): other files can't declare them `flat`/`sym`, and a `chain`
from another file may only put frozen operators first and in an order their theory already
chains them in (`check_chain_not_frozen`) -- so its generated conclusions only ever use the
file's own operators. In addition, packaged theories can't be shadowed by a local file of the
same name, and `def` only accepts `=`/`iff` from the packaged `equality.kurt`/`propositional.kurt`,
since a definition is conservative only if they are reflexive. Regression:
`proofs/soundness/frozen-operators-cannot-be-changed.kurt`.

### 8.6 `use` inside proof blocks, and `--strict`

`use` inside `proof`/`assume`/`case`/`let`/`pick` is rejected: `assume A` with `use B` inside
used to close as `A implies B` "by impl-intro", a seemingly proven fact that rests on an
unproven axiom. It stays allowed at a file's top level and inside `sandbox`/`expect`, whose
content is discarded (`block_forbidding_declaration`, shared with `load`/`def`/`chain`/`inline`
and, since 2026-10-16, every grammar declaration -- `infix`, `prefix`, `postfix`, `brackets`,
`arity`, `binder`, `flat`, `sym`, `alias`, `sort`: not a soundness issue by itself, but their
notation was never actually scoped to the block either, since a surviving formula that needs it
locks the declaration in for good, doc/kurt-ref.md §11.2; regression:
`proofs/errors/grammar-declaration-in-a-block.kurt`). With `--strict`, untrusted files may not
contain `use`, `todo` or `chain` at all, so a checked file is proven entirely from trusted
theories. What `--strict` doesn't cover: the trusted theories themselves (their axioms are
trusted by definition), and statements that are safe by construction (`def`, syntax declarations
for new operators). Regressions: `proofs/debug/use-not-allowed-in-proof-blocks.kurt`,
`tests/test_strict_mode.py`.

### 8.7 Bug found and fixed: set.kurt was inconsistent, and had an unsound axiom

`set.kurt` had an unrestricted comprehension `{ $z | P }`, so Russell's set `{ x | x ∉ x }`
could be defined and `false` derived in about ten lines -- after `load set`, everything was
provable. It now follows Zermelo-Fraenkel set theory in a small version: separation
`{ $z ∈ $A | P }` only forms subsets of a given set (for Russell's set that only shows `R ∉ A`),
and the empty set, unions, power sets and function spaces are given by their own axioms;
`in-intersection` is now proven from the definition of `∩`. Separately, the axiom
`use $A ⊂ $B ≡ $x ∈ $A implies $x ∈ $B` had a free `$x` on its right-hand side, so a single
`c ∉ A` gave `A ⊂ B` for any `B`; it was redundant next to the correct `def` with `∀` and is
gone. Regressions: `proofs/soundness/russell-set-cannot-be-formed.kurt`,
`proofs/soundness/subset-needs-all-elements.kurt`.

### 8.8 Matching `sub`: generate candidates, then check each one

Matching a formula `G` against `sub $x a A` (find `a`, `A` with `G == A[$x := a]`) used to
accept candidates as they were constructed, trusting the construction. A random round-trip test
(`tests/test_sub_matching.py`: build `A` with holes, pick `a`, compute `G`, match `G` back)
found a candidate that isn't a decomposition at all -- the hole in a binder's own slot,
`forall $x (...)`, with `a` left unconstrained -- which the old `bound_var_safe` pre-check let
through; and gaps: no solution for a structured body with an unknown `a` (`sub $x $a (R $x d)`),
nor for a known body with an unknown `a`. Now `sub_solutions` generates candidates (all
decompositions of `G`, or, for a known `A`, every subterm of `G` as `a`) and `sub_holds` checks
each one by computing `A[$x := a]` with the same capture-avoiding substitution used everywhere
else, normalizing, and comparing with `G` -- so the generator can only make matching slower or
incomplete, never unsound. Nested `sub` is no longer allowed in axioms (it never matched in a
conclusion anyway); a rule about two variables is applied once per variable.

### 8.9 Bug found and fixed: a rule variable could depend on a `forall` premise's variable

A premise `forall $x ...` is searched with a fresh variable `v` for `$x`, blocked as domain so
that it can't be assigned. But nothing kept *other* variables of the rule from taking a value
containing `v`: with the fact `$a ^ 1 = $a`, the premise of `(forall $x ($x = $T)) implies Q`
was satisfied by `$T := v ^ 1` (since `v = v ^ 1`), so `$T` depended on `$x` after all and `Q`
followed -- although "some term equals every x" holds only in a one-element domain. This is
older than this week's changes (it also happens at commit `79604ef`). Now such variables are
also recorded in `State.eigen` (`block_eigen`), and a term variable of the rule (the
pattern side) can't take a value containing one; a statement variable `%A` may (it is *meant* to depend on
`$x`, as in "forall-elim"), and so may the variables of a fact (the other side), since a
universal fact may be instantiated at the fresh variable. Regression:
`proofs/soundness/forall-premise-fresh-variable-stays-generic.kurt`.

### 8.10 Term binder bodies that depend on the bound variable

For sums (and later `max`, `sup`, `lim`), an axiom must be able to talk about a summand `$T`
that depends on the bound variable. Letting every `$T` capture it would change what existing
axioms mean (in `(forall $x ($x = $T)) and (P $T) implies Q`, `$T` is one fixed term). So only
a variable that occurs exclusively as the *whole* body of binders over the same variable, or as
the body of `sub` for it, may (`find_dependent_vars`, recorded in `dependent_vars` when a
formula is stored, checked in `may_capture`): such an axiom only ever uses `$T` for the bound
variable or with something substituted for it, so the dependence is what it means. Being just
somewhere inside the scope isn't enough -- the first version allowed that, and the stored fact
`exists $y (not ($x = $y))` (from `forall x (exists y (not (x = y)))`) then gave `exists y (not
(y = y))`; `capture-avoidance-blocks-unsound-instantiation.kurt` caught it. Regression:
`proofs/soundness/dependent-summand.kurt`. Until 2026-10-25 the search put the hole of a `sub $x $a $T`
into any `$T` when it matched a term against it (`sub_solutions` blocked `$x` as a domain only), also
into a `$T` that depends on no binder -- the kernel, with the same criterion (`k_dependencies`), rejected
the step (`P($a) ⇒ Q(sub $x $a $T)` with `$T := $x`). Now `$x` is blocked as a range too, so
`may_capture` decides. Regression: `proofs/soundness/sub-body-takes-the-hole-only-if-dependent.kurt`.

### 8.11 Quantifiers with a condition: rules instead of a hard-coded rewrite

`remove_outer_forall_quantifiers` used to rewrite a stored or claimed `∀ (cond) body` into an
implication `cond ⇒ body` with a fresh variable. That made conditioned `∀` work, but only `∀`:
there was no way to say what a condition means for any other binder (`∃ $d > 0 ...` had no
exists-intro at all, and `lim $x > 0 a T` couldn't be defined). Now a condition is just part of
the formula, and rules say what it means: in a rule, a binder `sub $x $v %C` stands for any
condition on the bound variable `$v` (`unpack_condition`), and logic.kurt has
"forall-cond-elim", "exists-cond-intro", "forall-cond-def", "exists-cond-def".

Matching (`sub_condition_match`): an expression's binder with condition `C` on its bound
variable `y` matches `sub $x $v %C` with `%C := C[y := $x]` -- *every* occurrence of `y` becomes
the hole, so the match is unique (no search), and `%C` never contains the bound variable, which
could otherwise escape its binder when the rule substitutes another value for `$x`. The body is
renamed from `y` to `$v`, which is blocked like any pattern binder. Three safeguards:

- a rule can use `%C` only as `sub $x ... %C` with the same hole (`check_condition_holes`),
  since on its own `%C` would mention the rule's `$x` -- e.g. `(∀ (sub $x $v %C) %P) ⇒ %C`
  would give `$x > 0` for any `$x`;
- an instance whose binder lost its bound variable -- e.g. `%C := 5 ∈ Nat` from a decomposition
  of `5 ∈ Nat ⇒ P 5` without a hole -- is skipped (`valid_binder_conditions` after
  `trigger_sub`, in `impl_elim` and `match_all_theory`), not stored or crashed on;
- a binder with a condition never matches one without.

`all_theory` used to yield the body of a stored outer `forall` as a separate fact; that loop was
dead code while every outer `forall` was stripped on storing, but would have yielded the body of
a conditioned one *without its condition*, so it was removed. `unpack_condition` now counts
distinct variables, so a condition may mention its variable twice (`$x > 0 ∧ $x < 1`).
Regression: `proofs/soundness/conditioned-quantifier-rules.kurt` (conditions can't be dropped,
weakened, swapped, or leaked; no capture in the body).

The cost: `∀ $x ∈ A (x ∈ B)` (from `let x ∈ A`) and `∀ $c ($c ∈ A ⇒ $c ∈ B)` (the definition of
`⊂`) are no longer identified silently -- one "forall-cond-def" step connects them
(`proofs/mafi1/01-two-equal-sets.kurt`, `proofs/natural-numbers/induction.kurt`).

The functions of `analysis.kurt` (`lim`, `sup`, `max`, ...) give a value for every argument, so
it has only introduction rules: `(lim $v $a $T) = $L ⇔ ε-δ` would, by reflexivity of `=`, prove
ε-δ for limits that don't exist. And "lim-cond-intro" needs `$a` to be approached by values with
the condition; otherwise ε-δ holds vacuously for every `$L`, and two limits would prove `5 = 6`
(`proofs/analysis/limit-with-condition.kurt`).

### 8.12 Bug found and fixed: renaming a bound variable nested a binder's arguments

`alpha_rename_binder_body`, under an inner binder with a condition, rebuilt it as
`[op, cond, [args...]]` instead of `[op, cond, *args]`, so `sum x (0, n) x` became
`sum x ((0, n) x)`. Nothing reached it before a binder with a condition (`∀ $n ∈ Nat`) had a
multi-argument binder (`sum`) in its body -- gauss.kurt, once the conditioned `∀` was no longer
turned into an implication. It made matching fail (a false rejection), not succeed.

### 8.13 Bug found and fixed: a chain's continuation line used its own operator

`get_chain_op` is meant to return the strongest operator of a chain so far (kurt-ref.md §4.6),
but returned the last one, so the continuation rows `a = b`, `< c`, `= d` claimed `a = d`
instead of `a < d`. The claim then simply failed to derive (a false rejection, not a false
proof). Regression: the end of `proofs/arithmetic/chains.kurt`.

### 8.14 Tuples keep their brackets; the comma is not flat

The comma used to be `flat`, so `(x, (y, z))`, `((x, y), z)` and `(x, y, z)` were one and the same
expression. That's harmless for argument lists, but makes a theory of pairs unsound: the natural
axiom `($a, $b) = ($c, $d) ⇔ $a = $c ∧ $b = $d` would give `x = (x, y)`, with `$a := x`,
`$b := (y, z)`, `$c := (x, y)`, `$d := z` -- flat matching splits a list of three into two
parts either way. Then the comma was right-associative (`infix , 5 4`, a triple was the pair
`(a, (b, c))`), and the round brackets went, so `{(a, b)}` and `{a, b}` were one term.

Since 0.9, the parser collects `a, b, c` into one list `(, a b c)` (not `flat`: a rule for a list
of two matches only a list of two), and round brackets around a list stay, as the tuple
(`post_process`): `(x, y, z)`, `(x, (y, z))` and `((x, y), z)` are three different terms, and
`{(a, b)}` is not `{a, b}`. Tuples are free -- two tuples are equal only if they have the same
length and equal components (set.kurt's "pair-eq", "triple-eq") -- which is what makes `def
f($x, $y) = ...`, a definition by the components of a tuple, conservative. Since todo 106 (a)
(2026-12-12), set.kurt's "triple" says that a triple is the pair nested to the right, `($a, $b, $c) =
($a, ($b, $c))` (true in the model: Lean's `(a, b, c)` is `(a, (b, c))`, the rule is proved by `rfl`),
so that `A × B × C`, the right-associative `A × (B × C)`, holds the triples. It is one equation between
two different terms, not a flat comma: `(x, y, z) = ((x, y), z)` and `x = (x, y)` still don't follow.
Regression: `proofs/soundness/tuples-keep-their-brackets.kurt`.

### 8.15 Bug found and fixed: the variables of an assumption counted as "for all"

An assumption was stored like any fact, so its free variables meant "for all": inside
`assume P $x`, `P $y` followed, closing gave `P $x ⇒ P $y`, and then from `P c` anything like
`P d` (the same with `assume %A`, which made every proposition true inside the block). This is
old, older than the kernel -- and the kernel didn't catch it, since it shared the wrong reading:
a wrong rule of the logic, not a wrong implementation, which search and kernel can't catch for
each other. Now the free variables of an assumption are fixed in its block (`fixed_vars`,
`is_var`): neither renamed nor instantiated, and variables again once the block is closed.
`proofs/natural-deduction/contraposition.kurt` had relied on it (its `assume A` stood for every
proposition, with a warning saying so); it now uses the excluded middle, as it should.
Regression: `proofs/soundness/assumption-variables-are-fixed.kurt`.

### 8.16 `calc`: bound symbols, exact numbers, and a bug with `0 * x`

`calc` used to compute `+ - * / ^` and compare with `= ≠ < <= > >=` by their names, whatever
they meant in the file, with Python floats (`0.1 + 0.2 = 0.3` failed). And for `*` with a
numeric part `0` it dropped the `0`, as for `+`: `0 * x` became `x`, so `P (0 * a)` followed from
`P a`. It also crashed on `1 / 0`, and put complex numbers into formulas (`(0 - 8) ^ 0.5`). Now
a theory binds its symbols to the built-in calculator (number.kurt: `calc + add, ...`), which
computes exactly (`int`, `Fraction`), and doesn't compute what has no exact value. The calculator
is part of what the kernel trusts; a binding is like an axiom, so `--strict` rejects it outside
the trusted theories, and the symbols of a trusted theory can't be bound anew.
Regressions: `proofs/debug/calc-edge-cases.kurt`, `proofs/debug/calc-bindings.kurt`.

### 8.17 The soundness review of 2026-09-29

Four systematic bug hunts -- blocks, quantifiers and substitution, parsing and `calc`, theories
with `def`/`load`/`--strict`/`.kurtc` -- each trying to derive something false with only the
packaged theories. What they found, and what was fixed (each with its regression test):

- `def` was not conservative: a variable only on the right (`def c = $y`: `c = 1`, `c = 2`), a
  left-hand side that is not the new symbol applied to distinct variables (`def c * 0 = 1`,
  `def f ($x + $y) = $x`), a `def` of an operator declared `sym`/`flat`, and a `def` inside a
  proof block, which then depended on the block's constants. Now the left-hand side is the new
  symbol applied (possibly curried) to distinct variables -- or the new symbol as an argument of an
  operator no formula mentions yet (`$f is injective`, subsequently removed in §8.23) --, the right-hand side has no other
  variables, and `def` is not allowed in proof blocks. `--strict` also rejects `sym`/`flat`
  outside the trusted theories. (`def-is-conservative.kurt`, `def-not-in-proof-blocks.kurt`; since
  2026-10-27 a `def` is allowed in a block again, local to it and kept out of the block's result,
  §8.51, `def-in-a-block-escapes.kurt`)
- set.kurt's "separation" didn't bind its variable: `{ y ∈ Nat | y = y }` gave `(0 + 1) = y`.
  Now `|` is a binder (an infix operator can be one), and separation abstracts every occurrence.
  (`separation-binds-its-variable.kurt`)
- The block rules: `let`/`pick` could take a variable that an enclosing assumption fixed (which
  then became "for all"); the free variables of a `let` condition counted as "for all" in the
  block (the bug of §8.15, for `let`); the witness of a `pick` could leave the block if it was a
  "vocabulary" symbol (`prop`, `arity`); a condition could bind another variable once its block
  was closed (`let (0 < a)` / `let (a < x)`: outside, `a < x` binds `a`); `load` in a proof
  block got around the ban on `use`. Fixed, each also in the kernel's block check; a guard
  compares the variables bound in a block's result inside and outside the block. Also: an empty
  `expect` counted as confirmed (by the error "no proof step"), an empty `sandbox` was rejected, a
  bare `todo` as a block's last line gave broken formulas, and a line that closed blocks by
  dedenting and then failed left `read_eval_loop` in a closed block (so `expect` missed the
  error, and the shell continued inside the closed block). (`block-rules.kurt`,
  `helpers/empty-expect.kurt`, checked by tests/test_expect.py, `load-not-in-proof-blocks.kurt`)
- set.kurt's "function-extensionality" was false for mappings as opaque objects (every object is
  in `∅ → B`, so `0 = 1`); removed. Since 2026-10-05 mappings are sets of pairs (`f ⊂ A × B`, one
  pair for each `a ∈ A`), and "function-extensionality" is a theorem, from the extensionality of
  sets. (`function-extensionality-needs-pairs.kurt`)
- `.kurtc` forgeries (a file with the right hash, but made-up certificates): a value could be given
  to a *constant* of a rule (`not ($x ∈ ∅)` with `∅ := Nat`), and `direction` let the kernel read
  any rule backwards, not only an `iff` (`false ⇒ %A` as `%A ⇒ false`). Both proved `0 = 1`. Now
  the kernel gives values only to variables and reads only an `iff` in one direction, and the
  replay aligns only canonical names and resolves `direction` only on an `iff`.
  (`tests/test_kurtc.py`, `TestForgedCertificates`)
- Powers: `calc` computed `0 ^ 0` to `1` (number.kurt leaves it open), and "pow-add"/"pow-mul"
  held for every base (`((-1) ^ 2) ^ (1 / 2) = (-1) ^ 1` gave `1 = -1`); now they need `$a > 0`
  and `0 ^ 0` stays as it is. Big numbers crashed Kurt (Python prints no integer with more than
  4300 digits) or hung it (`(3 ^ 10000) ^ 10000`): `calc` computes no result with more than 1000
  digits, and a longer literal is a `ScanError`. Not a soundness bug, but a misreading: `^` was
  left-associative and weaker than the prefix `-` (`- 2 ^ 2` was `4`); now `notation _^_ 75 74` and
  `notation -_ 72`. (`powers-and-big-numbers.kurt`)
- Crashes (a Python traceback instead of an error; not unsound, but a student can't tell): a chain
  continuation with more after it (`  < b = c`), a line at a chain's indentation that didn't
  continue it (the next dedent then closed one block too many -- also a chain continuing a
  block-opening line), several `pick`s on one line, `local` at the start of a line, an operator
  in parentheses applied to arguments (`(implies) A`; `(implies) A B C` ignored `C`), `()` alone,
  nesting beyond Python's recursion limit, a loaded constant that is a `var` in the loading file.
  In the shell, a failing line now leaves the indentation and chain state as before the line
  (except for the blocks it closed, and the block whose first line it was), and a line evaluated
  again after an `expect` closed can fail without killing the shell.
  (`proofs/errors/no-crashes.kurt`, `tests/test_shell_errors.py`)
- Search bugs that only the kernel caught (each a `KernelError`: never unsound, but a file stops
  with "a bug in Kurt"): matching two binders renamed the expression's bound variable to the
  rule's even where that one was free in the body (a capture); computing a `sub` unblocked a
  variable of the goal, since a bound and a free variable can have the same name (now only the
  rule binder's block from matching ends there, `unblock_as_before`); a rule's condition `sub $x
  $v %C` could compute to one that binds another variable (`$y > $v` -- the search skips such a
  match, `BinderMisread`); an operator variable matched a binder like `max`; and a bound
  variable of the goal was proposed as the value to substitute (`subterm_candidates`).
  (`search-bugs-the-kernel-caught.kurt`)
- Minor: the symbols of a trusted theory could be declared anew (`prop Nat`, `notation _Nat_ 50 50`,
  after which `0 ∈ Nat` didn't parse) -- now `check_not_frozen` for every declaration; `save`
  could overwrite any file, also with `--strict` and from a loaded file -- now only `.kurt` files,
  not named like a theory of Kurt, and neither with `--strict` nor in a loaded file; a `local`
  `def` counted as "required by an exported fact" for facts the file only passed on from a
  loaded one; `alias Q $x` and alias cycles; a symbol bound to two operations of the calculator;
  `1.0` was not the number `1`; negative numbers printed as `P -1` (read back as `P - 1`);
  set.kurt's `notation [_]` never survived `load set` (removed, and the survives-`load` test
  covers brackets now); the shell's `\bot` became `□ot`; a byte order mark was a scanning
  error. (`theory-symbols-are-frozen.kurt`, `review-small-fixes.kurt`,
  `def-in-the-main-file-of-a-loaded-operator.kurt`, `tests/test_save_command.py`,
  `tests/test_theory_syntax_survives_load.py`, `tests/test_shell_errors.py`)

### 8.18 Found by translating to Lean: a `let` constant counted as a variable in nested blocks

`let %E` makes `%E` a constant of its block. But `is_var` only looked at the constants of the
current level: in a block inside the `let` block, a `$`- or `%`-name counted as a variable again.
So `let %E` / `assume %E` / `Q` was accepted (`Q` is an instance of the "for all `%E`"
assumption), closing both blocks gave `%E implies Q`, and with `%E := true`, `Q` from nothing --
also past the kernel, which shares `is_var`. Now a `$`/`%`-name is no variable if an enclosing
level made it a constant. That uncovered a second gap the first one had hidden: `bool_expr`
counted a `%`-name as a statement only while it was a variable, so the `let` constant `%E` was not
a statement, and and-elim no longer applied to `%E ∧ %F`. A `%`-name is a statement now also as a
constant. Found while translating `proofs/natural-deduction/lemma.kurt` to Lean
(`kurt --lean` writes the Lean file): Lean's kernel didn't accept the step.
(`let-constant-stays-constant-in-nested-blocks.kurt`)

### 8.19 The scope of a binder's middle arguments

Every argument of a binder used to be inside the scope of its variable: in `sum x (0, n) (sum x
(0, x) x)`, the inner range `(0, x)` was the inner `x` -- not what it means in mathematics -- and
the kernel was inconsistent about it (`k_dependencies` treated the middle arguments as outside,
`k_instantiate` as inside). Since 2026-10-05, only the condition and the last argument (the body)
are inside (`binder_scope`), in the search (free and bound variables, renaming, substitution,
alpha-equivalence, matching of binders) and in the kernel (`k_equal`, `k_free`, `k_instantiate`,
`k_replace`, `k_constants`). (`binder-middle-arguments-outside-scope.kurt`)

### 8.20 Conditional rewriting (2026-10-05)

A rewriting step may use a rule with conditions (`$a ∈ K ⇒ 1 · $a = $a`): when the goal differs
from one of the latest facts at a place `s`/`t`, and no fact `s = t` is known, the search derives
the instance `s = t` with a rule with a specific conclusion whose conditions are facts (one
`impl_elim`, as for any line), adds it as a step of its own (line `17a`) with its certificate,
and then rewrites with it ("equal-elim", or "iff-subst" for `⇔`). The kernel checks both steps as
usual -- nothing new in the kernel. A derived instance with a fixed variable of an assumption
stays in the block like every fact there; one with free variables outside a block holds for all
values, since it was derived for arbitrary ones (blocked as domain).
(`conditional-rewriting-needs-the-conditions.kurt`, `proofs/debug/conditional-rewriting.kurt`)
With `calc on`, the instance may also come from an equation without conditions (`A(0, $n) = $n + 1`
for `A(0, 1) = 2`, computed; plain rewriting with the equation gives `A(0, 1 + 1)`): the same
`impl_elim` against the fact, the same step `17a` -- nothing new in the kernel
(`proofs/debug/calc-after-unconditional-rewrite.kurt`, 2026-12-01).
Since 2026-12-01 the step `17a` isn't printed: the rewriting step cites it by its rule and the lines
of its premise (`by equal-elim(K7(12), 16)`, `Formula.instance_step`, `cite`). Only the text of the
reason changed: the instance is a formula of the theory with its own certificate as before, the
certificate of the rewriting step cites it, `cert` and the hover show both.

### 8.20a A part of a premise computed by the calculator (2026-12-01)

With `calc on`, a part of a rule's premise may be computed instead of found among the facts: `$m > 0
∧ $n > 0` of "A-succ-succ" with `$m := 1`, `$n := 1` is `1 > 0 ∧ 1 > 0`, which the calculator gives
without a line `0 < 1`. Only if the conclusion gave every variable of the premise its value (one
`contains_unbound_var` on the whole premise in `impl_elim`, `calc_state`): nothing is guessed, not a
value of a variable that only the premise has, and not one that a fact of another part would give
(a transitivity `$a = $b ∧ $b = $c` would otherwise compute every `$b = $c`). A part that computes to
false, or doesn't compute (a variable, a symbol without `builtin`), gives no step. The certificate
lists the computed parts (`Certificate.calc`); the kernel computes each again, as a step `calc`, and
accepts a part of the premise's instance only if it holds and computes to the same expression
(kurt-kernel-code.md §4.7). The reason names it: `by A-succ-succ(calc)`.
(`proofs/debug/calc-premise.kurt`)

### 8.21 The variable of a binder with a condition is stored (2026-10-06)

Which variable `∀ C ...` binds was read from the condition `C` again whenever it was needed --
in matching, substitution, renaming, the block rules, the kernel (`unpack_condition`,
`k_bound`): the symbol of `C` that is new or a variable on the current level. That depends on the
level: a block's constants are free again when it closes (§8.17: `let (0 < a)` / `let (a < x)`
gives `∀ (0 < a) (∀ (a < x) ...)`, where `a < x` outside the block would bind `a`), so a guard
refused such blocks. And `∀ x > 0 ...` with a new plain `x` was rejected outside of blocks.

Now the variable is decided once, when the line is read (`mark_bound_variables`, in
`post_process`, before the normal form reorders `sym` operators): the first symbol of the
condition, as written, that is new or a variable and not bound by an enclosing binder. It is
stored with the condition, as the internal node `[bound:, x, C]` (`bound_condition`;
`BOUND_SYMBOL` can't be written), which every reading takes as it is: `unpack_condition`, the
kernel's `k_bound`. The block rules build the same node for `let` (with the block's own names,
`let_names`), and a rule's `∀ (sub $x $v %C)` gives `[bound:, $v, ...]` when its condition is
computed (`trigger_sub_core`, `k_evaluate`). So a binder binds the same variable for the rest of
the file; the guard for blocks (`binder_reading_changes`, `k_reading_changes`) stays as a check
that can't fail any more. A printed formula reads back the same: the variable skips the symbols
bound outside (`e` in `∀ (0 < e) (∀ (e < x) ...)`). All 299 proof, theory and lesson files were
written with the variable first already; their output is unchanged. (`binder-variable-stored.kurt`,
`block-rules.kurt`)

### 8.22 Bug found and fixed: `def` of an argument of an operator with a meaning (2026-10-06)

Found by an external review (dev/astra-suggestions.md, in git history, finding 1). The special form of `def` with
the new symbol as an argument of an operator (`$f is injective`) only checked that no fact mentions
the operator. But an operator can have a meaning without a fact: with `plus` bound to the
calculator's `add`, `def c plus $x = 0` was accepted, and then `c plus 0 = 0`, `c plus 1 = 0`,
`c = 0` and `0 plus 1 = 0` by calc, `1 = 0`, `false` -- a complete proof of `false` without `use`
or `todo`. The kernel can't see it: it trusts the definition as a fact. Now the form needs an
operator without any meaning yet (`operator_meaning`): no fact mentions it, it isn't bound to the
calculator, `flat`, `sym`, in a `chain`, a binder, or of the core or a trusted theory.
(`def-needs-an-operator-without-meaning.kurt`). This restriction was insufficient; §8.23 removes
the exceptional form entirely.

### 8.23 Definitions: recursion, batches, and diagonalization (2026-10-07)

The follow-up review found three complete proofs of `false` accepted even with `--strict`:

- `def liar iff not liar` gave a contradictory recursive equivalence.
- `def p iff true, p iff false` validated both entries before introducing either symbol.
  Likewise, `def p iff q, q iff not p` admitted an indirect cycle.
- `def c rel $x iff not ($x rel $x)` passed the new operator-meaning guard from §8.22:
  substituting `c` for `$x` yielded `(c rel c) iff not (c rel c)`.

Definitions now reject occurrences of their new symbol on the right (aliases are already
resolved by parsing). A batch is validated left to right in a disposable declaration scope:
all earlier names, including right-hand-side names, are visible to later entries. Only a fully
validated batch adds facts and declarations to the actual knowledge base. Strict-mode
undeclared-name checks also run before any definition is committed.

The exceptional “new symbol as argument” form is removed; its absence-of-meaning check was
not a conservativity argument. Write `injective($f)` instead of `$f is injective`. The fresh
head itself must also have no semantic declarations: `notation _plus_ 60 60; calc plus add` did not
make `plus` a constant, so `def $x plus $y = 0` previously passed too in ordinary mode.

`tests/test_definition_soundness.py` keeps the complete contradictions, checks strict and
ordinary API calls and strict CLI JSON results, exercises aliases and failed-batch recovery,
and retains positive controls for ordinary functions, predicates, and successive definitions.
This closes these demonstrated defects, not a formal proof that the whole checker is sound.

### 8.24 Syntax properties must preserve the expression tree (2026-10-08)

Two declaration combinations changed a parsed term's meaning inside the normal form trusted by
both search and the kernel:

- A symbol could be prefix, infix and `flat`. Flattening `not f (A f B)` erased the unary node
  and produced `not (A f B)`. The two consistent assumptions `not f (A f B)` and `A f B` could
  therefore derive `false`.
- An infix `binder` could also be `sym`. Symmetric sorting exchanged its bound-variable operand
  and its body, so `x q y` and `y q x` acquired the same normal form. Again, two consistent
  assumptions could derive `false`.

Kurt then rejected prefix/`flat` overlap and every binder combination whose normalization or fixed
meaning conflicts with scope (`prefix`, `flat`, `sym`, `chain`, `calc`, or `var`). `flat`, `sym`,
`chain`, `binder`, and calculator bindings imply `const`; chain members also imply a statement as
their result. Variable operators may still have fixity, arity, and a prop signature, but not fixed
associativity, commutativity, binding, transitivity, or calculator semantics. This makes the
distinction visible in ordinary output and keeps `group.kurt` intentional: its local `var ∘`
is schematic and is not exported, while its exported `notation _∘_ 70 70` still leaves a loader
free to choose `var ∘` or let first formula use declare `const ∘`.

Since todo 73 (2026-12-07) the prefix and the infix operator of a token are two heads, `f_` and
`_f_`, and flattening `_f_` can't reach an `f_` node: `f (A f B)` keeps its prefix. The prefix/`flat`
restriction is lifted. The two assumptions above stay in the regression file, where `false` is now
not derivable.

The same audit made declaration categories order-independent: explicit `arity` cannot later be
changed into fixity; brackets reject earlier arity/prop/calculator declarations; statement
places must be distinct and within the known arity in either declaration order; and `prop [`
applies to the combined bracket expression. Calculator relations/membership imply a statement as
their result, while arithmetic and literal operations reject a declaration with a statement as result.
`tests/test_syntax_soundness.py` and
`proofs/soundness/declaration-properties-do-not-change-meaning.kurt` retain the contradictions
and both declaration orders.

### 8.25 Failed declaration lines are atomic; independent theory checks (2026-10-08)

Comma-separated declarations were applied one item at a time. In the shell and language server,
`notation f_ 10, f 20` reported an error for the second item but left the first `notation f_ 10` in the
live session; `const`, `prop`, and `arity` behaved likewise. Every declaration batch is now
validated in a disposable child knowledge base before any part is committed. Tests continue in
the same `Shell` after each rejected line and verify that no prefix leaked.

The audit also added semantic checks independent of Kurt's search and certificate kernel.
`tests/test_prop_semantics.py` exhaustively truth-table checks all 21 pure propositional
rules/theorems exported by `propositional.kurt`. `tests/test_numbers_semantics.py` evaluates all 76
`number.kurt` axioms over small exact integer/rational samples, skipping only individual
samples where an operation is mathematically outside that sampled interpretation. Both pass.
These finite checks catch incorrect trusted axioms in their covered domains; they are evidence,
not a consistency proof for the theories or the implementation.

`tests/test_first_order_semantics.py` (2026-10-16) extends the oracle to the theories with
quantifiers, `sub` and binders. A small finite-model evaluator -- `∀`/`∃`/`∃!` by enumeration,
also with a condition (`∀ $x ∈ $A ...`), `=` as identity, `sub $x $a %A` by substitution, and
a schema variable `%A` as a table over the variables it may depend on: the hole of every `sub`
applied to it and the variable of every binder it occurs under directly, but never a binder's
variable `$w` it only reaches through `sub $x $w %A` (the proviso "`$w` not free in `%A`"; the
reading of doc/kurt-ref.md §4.4, made executable) -- checks that every statement holds in
*every* interpretation: all assignments of its free variables, all tables (the free variables
need no tables: for a fixed assignment, a formula is just some predicate of the remaining
variables, and the loop over the assignments covers each). It covers all 13 `use` rules of
logic.kurt and both of equality.kurt over the domains of 1 to 5 elements, "iff-subst" of
propositional.kurt (the one rule the truth tables skip, a `sub` over the two truth values), and all 31
statements of set.kurt -- 17 axioms, the 3 definitions and the statements of the 11 theorems --
in transitive universes of 5, 10 and 21 hereditarily finite sets: every object is a set, as the
theory assumes, pairs are Kuratowski pairs `{{a}, {a, b}}`, and `×`, `Pow`, `map A B` (the set of
all mappings, as sets of pairs), the composition `g ∘ f` and `{$z ∈ $A | %F}` are computed. A budget of 60000 samples per
statement and model picks the universes: the larger ones only for a statement with few free
variables and binders ("function-space", with three free variables under three nested `∀`s,
and "separation", with a table over the whole universe, stay in the one of 5 sets). No finite
universe is closed under `Pow` and `map`, and `fst ∅` or `f a` of a non-mapping has no value, so
a sample with an undefined value is skipped (as 1/0 is in the numbers test), and the test asserts
that every statement keeps samples in which its antecedent holds -- no check passes vacuously.
Everything holds; wrong rules built from the right ones (`∃ ⇒ ∀`, the converse of
"forall-elim", "existsunique-unique" with `∃` for `∃!`, `∪` read as `∧`, `fst` as `snd`) fail,
as the oracle's own sanity check. Not covered: natural.kurt and the other theories of numbers
with `Nat` -- `n ∈ Nat ⇒ n + 1 ∈ Nat` has no finite model, and the `induction` schema would
need one (test_numbers_semantics.py covers the arithmetic laws by sampling instead).

### 8.26 Optional sorts constrain schema instantiation (2026-10-08)

Checking a sorted rule only when its source was parsed was insufficient. For example, after
`nat n` and `vec v`, the rule `(P n) implies Q` could match the fact `P v` because the unifier
still distinguished only statement from term variables. That would erase the meaning of a
sort precisely when a schema was used. Fresh internal schema variables now retain their declared
sorts. Both directions of two-sided unification reject a value that lacks a variable's sort, and
the certificate kernel repeats the check independently. The constraints survive `load` without
exporting or occupying the source variable's local name. `tests/test_sorts.py` covers both local
and imported cross-sort attempts.

The same audit found an older asymmetry in the reverse unification branch: it compared an
expression-side variable's kind (statement or term) with itself instead of with the proposed value. It could
therefore bind a statement variable to a term, or a term variable to a formula, when that
variable appeared on the less common side of two-sided matching. The comparison now uses the
proposed pattern; `tests/test_match_exprs_to_patterns.py` covers both rejected directions.

### 8.27 Follow-up adversarial sort audit (2026-10-08)

After bare sort declarations became exportable, a second audit exercised declaration order,
arity/fixity changes, aliases, duplicate and conflicting loads, flat/symmetric operators, binding
scope, `sub`, schema freshening, both matching directions, independent certificate checking,
cached replay, sessions, LSP state, and the standalone build. No further soundness defect was
found.

The permanent additions target boundaries that were previously covered only indirectly. A later
grammar declaration must revalidate an existing sort signature; a sorted binding position gives
the bound name that sort inside the body but does not admit an unsorted constant; and malformed
paper-form lambda typing judgments are rejected. `tests/test_kernel.py` also changes a genuine
certificate so a `nat` schema variable is instantiated by a `vec` constant and the supporting
fact is changed consistently. The independent kernel rejects the forged step on the sort check,
confirming that this guarantee does not depend only on search.

### 8.28 Bug found and fixed: n-ary `case` assigned semantics by the name `or` (2026-10-09)

The first general n-ary `case-elim` implementation treated every flat operator on statements literally
named `or` as logical disjunction. A file could declare a fresh operator with that spelling, add
unrelated facts `A or B`, `A implies G`, and `B implies G`, and derive `G` without ever loading or
axiomatizing disjunction elimination. The certificate kernel repeated the same name-based rule,
so independent replay did not catch the mistake.

N-ary case elimination is now a derived, bounded shortcut. Search first finds a known theorem of
the exact general binary schema `(A or B) and (A implies C) and (B implies C) implies C`, with
three distinct statement schema variables, and records that theorem in the certificate. The kernel
independently checks that the theorem is in scope and has that general shape before checking the
flat disjunction and one exact branch implication per alternative. Thus a theory may give its
`or` this behavior explicitly, while the spelling alone has no logical force. Regressions cover
the original false derivation and certificates with a missing or malformed supporting rule
(`tests/test_nary_case.py`, `tests/test_kernel.py`).

### 8.29 Bug found and fixed: an `alias` didn't count as a declaration of its name (2026-10-09)

A symbol is declared by one file only (§7.0), but `alias` didn't record its file: propositional.kurt's
`alias ∧ and` and modal.kurt's `∧` (an object-level constructor, not Kurt's `and`) loaded together
without an error, and afterwards `∧` read as propositional's meta-level `and` -- a modal formula written
with `∧` silently became a different statement. Now `alias` declares its name like `infix` or
`const` (`declare_origin`), so the two theories can't be loaded together, as modal.kurt says.
(`alias-declares-its-name.kurt`)

### 8.30 Bug found and fixed: `iff`, `or`, `not`/`false`, `=` had their meaning by their name (2026-10-09)

The engine gave several symbols a meaning by their name alone: a fact `A iff B` was used as two
implications, `case` split an `or`, an `assume` block ending in `false` gave `not`, and `def`
defined with `=`/`iff` (checked against the packaged theories only for `def`). A file without
propositional.kurt that declared its own `iff` -- meant as any relation -- got `A` from `A iff B` and `B`
(§8.28 was the same for `or`). Now these meanings are roles that a trusted theory assigns with
`builtin` (propositional.kurt: `builtin _iff_ equivalence, _or_ disjunction, not_ negation, false falsum`,
equality.kurt: `builtin _=_ equality`), with the `prop` signature the role needs, one symbol per
role; the search and the kernel ask for the role, never the name. The calculator's bindings
(formerly `calc + add`) are `builtin` too. (`engine-roles-not-by-name.kurt`)

The quantifiers followed: `forall`/`exists` are no longer part of the core, but declared in
logic.kurt with `builtin forall universal, exists existential`; the stripping of outer `∀`s,
`let` ("forall-intro") and `pick` ("exists-elim"), and the kernel's checks of them, ask for these
roles. Without `load logic`, `forall` is an ordinary word (`forall-without-logic-is-a-word.kurt`).

### 8.31 Bug found and fixed: a derived fact's variable could depend on a bound variable (2026-10-11)

§8.10 decided by the form of a formula alone which variables may depend on a bound variable --
also for a *derived* fact. A proof with `let c` that ends in `(Q x 0 c) = (Q x 1 c)` proves it for
every term `c`; stored without its `∀`, `c` was the whole body of two binders over `x`, so it
counted as dependent, and `(Q x 0 x) = (Q x 1 x)` followed -- false for `Q v a T` read as "the
value of `T` at `v = a`", which satisfies the only axiom `(Q $v $a $c) = $c`. Found while writing
the rules of derivatives (2026-10-11). Now only a postulated formula (`use`, `def`, `todo`:
`POSTULATED`) has dependent variables, and not the variables of its written-out outer `∀`s
(`Formula.first_order`): its form says what its author meant; a derived fact or a claim is about
terms. The kernel decides the same on its own (`k_rule_dependencies`).
(`derived-fact-variables-are-terms.kurt`)

At the same time, the criterion of §8.10 was widened, for the rules of derivatives: a `$T` that is
the whole body of a binder over `$i` may also occur *inside* the body of a binder over `$i` (or of a
`sub` for it), e.g. `(diff $v $a $S) ∧ (diff $v $a $T) ⇒ (deriv $v $a ($S + $T)) = ...` --
every occurrence is a function of the same `$i`. Without an occurrence as the whole body, `$T`
stays a fixed term, so the counterexample of §8.10, `exists $y (not ($x = $y))`, is unchanged.
(`dependent-summand.kurt`: "sum-add", and "sum-other": a binder over another variable doesn't
count.)

### 8.32 Sets by their elements, and the rules Kurt adds for them (2026-10-12, 0.9)

The singleton `{a}` couldn't simply be an axiom: `{a}` and the set-builder `{z ∈ A | P}` were the
same kind of term, the bracket `{ }` around one expression, so `$x ∈ {$y} ≡ $x = $y` also read the
inside of a set-builder as `$y`, and `false` followed in four lines (from `(z ∈ ∅ | z = z) ∈ {z ∈
∅ | z = z}` by it, then "separation"); and `{a, b}` was `{(a, b)}`. No released theory had such a
law. Now set.kurt's roles (`builtin { } setbrackets, | setbuilder`, `builtin ∅ emptyset`, only
for a trusted theory) make three kinds of terms (`set_terms`): `({} a b)` by the elements, the
`|` term itself for a set-builder (`|` outside braces is an error), `∅` for `{}`; and "singleton"
is in set.kurt. (`sets-by-their-elements.kurt`, in `proofs/soundness/`)

For each set by its elements in a line, Kurt adds rules to the level of the file, read from the
source `<set enumeration>` like the generated rules of `chain` (`generate_enumeration_rules`;
trusted, `local`, checked by the kernel like any rule): "element-i-of-n", `$yi ∈ {$y1, ..., $yn}`;
"enumeration-n", `$x ∈ {$y1, ..., $yn} ≡ $x = $y1 ∨ ... ∨ $x = $yn`; and for a set of constants,
"enumeration" of that set itself (with free `$y`s, the disjunction fits a goal in all n! orders).
Found by the kernel while writing the test: a set with the constant of a block (`let y`, then `y ∈
{y, a}`) first counted as a set of constants, so its rule mentioned `y` at the level of the file,
and the kernel refused the closing `∀ y (...)`: `y` was not new in the `let`. Only constants of
the file's level count now (`proofs/set-theory/sets-by-their-elements.kurt`).


### 8.33 Bug found and fixed: the kernel didn't check that the fresh names are fresh (2026-10-14)

A certificate names the fresh variables with which the search stripped the `∀`s of a premise
(`premise_fresh`, `fact_fresh`), and the kernel strips with exactly those names; it checked that
they get no value and that no value depends on them -- but not that they are fresh. A certificate
that stripped `∀ y P(y)` with the constant `c` was accepted with the fact `P c` ("from `P(c)`
conclude `∀ y P(y)`"), and one that stripped with the variable `x` fixed by `assume R(x)` turned
"for this `x`" into "for all". The search never makes such certificates, and `.kurtc` files can't
name these variables (their names are mapped to new ones), so nothing was proved wrongly -- but
it is the class of bug the kernel exists to catch (§0). Now each fresh name must be one that only
the search makes (`$$07`, `%%07`), named once, not fixed by a block, and in neither the goal nor a
cited fact. Found by a hunt for kernel bugs with hand-made certificates; regression:
`tests/test_kernel.py` (`test_the_fresh_variables_are_fresh`).

### 8.34 Bug found and fixed: `calc` computed `3 ∉ S` for any set (2026-10-14)

`numeric_comparison_holds` read a negated membership `¬(a ∈ S)` as computable when `a` was a
number -- without asking whether `S` is a set of the calculator (`CALCULATOR_SETS`: `Nat`, `Int`,
...). Then the positive check was false, so the negation "held": `3 ∈ {3}`, `3 ∉ {3}`, `false`,
also with `--strict`. The kernel's `calc` step calls the same function, so it agreed. Now the set
must be one of the calculator's. Regression: `proofs/soundness/calc-membership-needs-a-set-of-the-calculator.kurt`.

### 8.35 Bug found and fixed: `calc` made `0 · y` the number `0`, also for a matrix (2026-10-14)

`calculate`'s shortcut "mul-zero" turned a product with a factor `0` into the number `0`, also
when another factor was symbolic. With matrix.kurt, `0 · [1, 2]` is the zero matrix `[0, 0]`, so
the normal form changed under substitution: `0 · y = 0` for every `y`, hence `0 · [1, 2] = 0 =
0 · [[1], [2]]`, `[0, 0] = [[0], [0]]` and (computed) `[0, 0] ≠ [[0], [0]]`. Now the shortcut is
taken only where no matrix can stand (no matrix brackets bound to the calculator), or with
numbers only. The kernel trusts `calculate_normalized` (§9), so it agreed. Regression:
`proofs/soundness/calc-zero-times-a-matrix.kurt`.

### 8.36 Bug found and fixed: an `alias` before a `load` changed a theory's symbol (2026-10-14)

`validate_against_loader` compared the declarations and definitions of the symbols a loaded file
shares with its loader, but not the loader's aliases: after `alias Nat ∅`, `load natural` made
every fact about `Nat` one about `∅` (`∀ n ∈ Nat (n + 1 = n)` was proved), and `alias false true`
before `load propositional` made `false` provable -- with `--strict`, so a graded exercise counted as
complete. The same `alias` after the `load` was refused already. Now a symbol of the loaded file
that is an alias in the loader is an error. Regression: `proofs/soundness/alias-before-load-is-rejected.kurt`.

All three were found by a hunt for soundness bugs with adversarial files (2026-10-14).

### 8.37 Bug found and fixed: `...` was a value of a variable (2026-10-14)

The rules for the elements of a set of n, `$y2 ∈ {$y1, $y2, $y3}` "element-2-of-3" (generated
once a set of three is used), matched a range like `{1, ..., 3}` -- three items in braces, the
middle one `...` -- with `$y2 := ...`. So `... ∈ {1, ..., 3}` and `... ∈ {5, ..., 7}` followed, and
with natural.kurt's "range" `... <= 3` and `5 <= ...`: `false`. (The rules of a set of constants
were not made for a set with `...`, but the general ones matched it.) `...` alone is no term: now
no variable takes it as its value -- in the search (`unify_exprs_with_patterns`, `is_ellipsis`) and
in the kernel, which rejects a certificate with such a value. Found while looking into a slow
search; regression: `proofs/soundness/ellipsis-is-no-term.kurt`.

### 8.38 Bugs found and fixed: an `alias` in a loaded file, and a claim withdrawn by `break` (2026-10-15)

The mirror image of §8.36: `const foo`, `use foo ≠ d "fd"`, then `load lib` where lib.kurt has
`alias foo bar` and `use bar = d "bd"` -- after the load, `foo` here was an alias of `bar`, and `foo
= d` followed "by bd" (no `false`: the stored `foo` of "fd" is a token of its own, so the
contradiction didn't match -- but the loaded file changed what the loader's symbol means, which no
check saw). `validate_against_loader` now refuses an alias of the loaded file whose name is a
symbol the loader knows, unless the loader has the same alias (a theory loaded twice). The same
hunt found that `show X`, `break` (which withdraws the claim, §9.5 of the reference) left nothing
open and nothing to do: a file of withdrawn claims was complete, and the grader
(`scripts/grade_exercise.py`) gave it full marks -- a withdrawn claim is a `todo` now. And a
`const q local` that an exported fact needs went out with the fact (the `def` case was refused
already, §7): refused too. Regressions: `tests/test_load_boundary.py`,
`tests/test_exercises.py` (`test_a_withdrawn_claim_is_not_complete`).

### 8.39 Bug found and fixed: a `$`-variable took a formula through "iff-subst" (2026-10-16)

A `$`-variable stands for a term, a `%`-variable for a formula (reference §3.2): after `load propositional,
equality`, `prop Q`, `arity Q 1`, `const c` and `use Q $x "qx"`, the direct instance `Q (c = c)`
is a type error. But the claim `Q (c = c)` was accepted, "by iff-subst(not-not, qx)". The search
matched the goal against the conclusion `sub %x %b %A` of "iff-subst" and cut the hole at the
*operator* `=` of `c = c` -- a node of the tree like any other, and a hole there is needed for a
term (`f = g` rewrites `f a`): `%b := =`, `%A := Q (%x c c)`. `=` has a statement as its result, so the
`%b` took it; "not-not" (`%A ⇔ ¬¬%A`) gave `%a := ¬¬=`, and the premise `sub %x %a %A` became `Q
((¬¬=) c c)` -- an application whose operator is itself an application. `bool_expr` had no case
for such a node and called it no formula, so the unifier's kind check (`compatible` in
`unify_exprs_with_patterns`, `$` with a term, `%` with a formula) let the fact's `$x` take `(¬¬=)
c c`. The kernel checked the sorts of the values (§8.26) but not their kind, so it agreed. No route
to `false` was found -- read untyped, a `$`-variable may stand for anything, and the instance is
true -- but it contradicts the rule, and a proof the type checker would refuse written out went
through. Now a node with a compound operator has the kind of its operator, in the search
(`bool_expr`, which every binding of the unifier goes through, also guided rewriting) and in the
kernel: each value of a certificate has the kind of its variable, read by the kernel's own
`k_is_statement` (a statement variable or symbol, an operator with a statement as its result, also a
compound one, a `sub` whose body is one); otherwise the step is rejected. Found while writing
doc/kurt-spec.md; regressions: `proofs/soundness/term-variable-takes-no-formula.kurt` (with the
right versions: a `%`-variable of the rule taking a formula, a `$`-variable a term, through the
same rule), `tests/test_kernel.py` (`test_the_value_has_the_kind_of_its_variable`).

### 8.40 Bug found and fixed: the hole of `sub` at an operator, a bare operator as a formula (2026-10-16)

The case of §8.39 had a second fault: the hole of `sub` was cut at an *operator* position. After
`load propositional, equality`, `prop R`, `arity R 1`, `const c` and `use R ((¬¬(=)) c c)` (an operator in
round brackets is the operator itself, as a term), the claim `R (c = c)` was accepted, "by
iff-subst(not-not, ...)": the hole of `sub %x %b %A` was cut at the `=` of `c = c` -- `%b := =`,
`%A := R (%x c c)` --, "not-not" (`%A ⇔ ¬¬%A`, `iff` is `sym`) gave `%a := ¬¬=`, and the fact was
the premise's instance. Both the unifier (`bool_expr`) and the kernel (`k_is_statement`) read the
bare `=` as a formula, since its signature says that it yields one -- but that is the result of
its *application*: `=` on its own is no statement. The same with a `prop P` of `arity P 2`: `R (P
c c)` from `R ((¬¬P) c c)`, and back. No route to `false` was found (read untyped, `(¬¬=) c c` is
`c = c`), but a bare operator is neither of the kinds the rule has (reference §3.2), and the
search's generator of holes (`all_single_hole_decompositions`, over `iter_nodes`, which visits
index 0 of every application) proposed it. Now the hole ranges over the subexpressions --
statements and terms --, never over an operator position (`hole_nodes`, also for the holes at
several occurrences, `replace_all_occurrences`); a `%`-variable takes no bare operator in the
unifier (`bare_operator_for`); and the kernel reads a symbol that takes arguments (an operator, a
function symbol with an arity) as a formula only at an operator position (`k_is_statement` with
`as_operator`), so a certificate with `%b := =` or `%b := P` is rejected (`k_has_kind`: a
`%`-variable a formula; a `$`-variable a term, i.e. no formula and no bare operator with a statement as its
result -- a bare `+` is a term, `_+_` in `group(R, _+_, 0, -_)`). Operator variables (`var ∘`
with `notation _∘_`) are a kind of their own: they match an operator through the unifier, not through a
hole, and take an operator whose result has their kind (`∘ := +`, `rel := sim` with a statement as its result); the
kernel tells them by their declaration, for the fresh internal name of a stored formula by its
origin (`origin_names`). The first version of the fix also took the hole away from the operator
position of a *function* symbol, so `f = g` and `R (f a)` no longer gave `R (g a)`; that was
given back the same day (todo 31): an operator that yields a term is a term on its own (`f`, `+`,
the `$inv := -` of group.kurt that the kernel already accepted), so the hole may be cut there
(`term_operator`); only an operator with a statement as its result, a binder and a compound operator are never a hole --
`P ⇔ Q` doesn't rewrite `P a`. And since todo 32 (also the same day) a bare operator with a statement as its result where
a statement is required is a type error (`bare_operator_as_statement` in `type_check_expression`,
which now also looks inside a compound operator): the attempts above can't be written any more
(`R ((¬¬(=)) c c)` is refused at its `use`), so the defenses of the search and the kernel are tested
with forged certificates. Regressions: `proofs/soundness/hole-never-at-an-operator.kurt` (the attempts
with `=` and `P`; the hole at an argument, also one whose operator is an application; operator
variables, also one with a statement as its result), `tests/test_kernel.py` (`test_a_bare_operator_is_no_formula`: the
forged certificates with `%b := =` and `%b := P`, in which everything else is right, accepted by
the old kernel).

### 8.41 Design: numbers and sets as sorts -- why extensionality has elements of every sort (2026-10-17)

Not a bug found, but the soundness argument of todo 34 (sorts with subsorts, doc/kurt-ref.md
§5.2). The objects of number.kurt and set.kurt are sets (set.kurt: `sort set real`,
`everything set`), the numbers among them (`real ⊂ set`); the rules of number.kurt are about
numbers (`default real`), those of set.kurt about all sets (`default set`, and `set` is the sort of
every object). So a number fits where a set is required -- `3 ∈ {3}` by "singleton", and the
elements of `{n ∈ Nat | n > 2}` by "separation" -- and a set where a number is required is a type
error (`{1, 2} + 0`, `Nat + 1`, `∅ < 1`; before todo 34 the first was accepted, by "add-identity":
junk, a statement about nothing). In Lean (todo 34, point 6) the objects are `ZFSet`, the reals
embedded; every rule must hold there, the `real` rules for the embedded reals.

Extensionality must be written with elements of every sort. A copy restricted to the numbers,
`(∀ c (c ∈ A ⇔ c ∈ B)) ⇒ A = B` with `c` of sort `real`, is false: `∅` and `{∅}` have the same numbers as elements
(none, `∅` not being one of the embedded reals) but are different -- so it proves `∅ = {∅}`, then
`∅ ∈ ∅`, then `false`. Kurt's extensionality has `$c` of sort `set`, all objects; a fact `∀ x (x
∈ A ⇔ x ∈ B)` with `x` a number (in a file with `default real`) doesn't give `A = B`. That is what
three rules of the implementation make sure of:

- *a binder has a sort, and two binders are the same only over the same sort* (`binder_node_sorts`,
  `equal_expr`, the kernel's `k_equal` with `k_binder_sorts`): `∀ x` over the numbers is not `∀ x`
  over everything. The sort is a function of the formula (its places, the declarations, the
  `default`), so a formula reads the same wherever it is read; a block's result gets the sorts of
  its constants from the block (`block_result_sorts`), and a line restates a fact only if it reads
  it with the same sorts (`sort_reading`) -- after `let c` with `c + 0 = c`, the result `∀ c (R c)`
  is about the numbers, `∀ c (R c)` written again about everything, and neither follows from the
  other (the first version accepted it as a restatement).
- *a rule's binder is used for a binder of a smaller sort only if the author wrote it `$$x`
  (polymorphic, todo 35) and the rule says nothing about its range* (`parametric_binders`, the
  kernel's `k_parametric_binders`): a `$$x` occurs only where it is bound, in `sub`s and as a side
  of `=` (the same identity in every sort), and each `sub` checks the sort of what it puts in
  (`trigger_sub`, `k_evaluate`). Anywhere else (`$$c ∈ $a`) the rule is refused where it is stated
  (`check_poly_marks`, `parametric_binders`), and a `$$x` that is free or bound by an outer `∀` too.
  The mark is the author's, the rest is checked -- before, the search computed which rules qualified,
  and a rule of analysis.kurt that happened to qualify was used for any binder. The quantifier
  rules of logic.kurt (`∀ $$x %A ⇒ sub $$x $a %A`) are such rules; so is "separation" with its
  `$$z`, which is why `4 ∈ {n ∈ Nat | n > 2}` follows for a number `4`. "extensionality" is not:
  its `$c` is in the body (`$c ∈ $a`), so it stays an ordinary variable of its sort, and its
  binder is matched only with one over the same sort. `proofs/soundness/poly-variables.kurt`. (A rule like `(∀ $x P($x)) ⇒ P($y)` is not either: relativized to the numbers it would give
  `P` for every `$y`.) Relativizing assumes every sort is inhabited.
- *`any` is a core sort* (`CORE_SORTS`, todo 35): every value fits `any` (the search's
  `sort_expr`, the kernel's `k_has_sort`/`k_sort_fits`), nothing of sort `any` fits another sorted
  position, and it is the sort of every symbol without one (§8.43, §8.45). A place of `any`
  constrains nothing (`analyse_sorts`), and `any` is no `default` of an operator position
  (`proofs/soundness/core-sort-any.kurt`). The rules of set.kurt about all objects (extensionality,
  ...) are stated over `any` (`default any` in set.kurt, group.kurt, field.kurt, vectorspace.kurt).
  (A second core sort `term`, of the symbols without a sort, was removed the same day, §8.45.)
- *a polymorphic binder of a rule's `∀` premise may stand for a fresh variable of a sort* (todo 35,
  `proofs/soundness/rewrite-under-a-sorted-forall.kurt`): "forall-iff", `(∀ $$x (%A ⇔ %B)) ⇒
  ((∀ $$x %A) ⇔ (∀ $$x %B))`, rewrites under a `∀` over the sets or the numbers. The premise's outer
  `∀` is stripped to a fresh variable, and the conclusion's `∀ $$x` is that variable, matched with
  the goal's binder (`binder_target`: it stands for a fresh variable of the goal's sort). The kernel
  accepts a value for such a fresh variable only if the variable is polymorphic (`k_is_poly_variable`)
  and the value is a variable that only the search makes (`$$…`), not fixed, in no fact: a rename of
  a bound variable, not a term (a premise `∀ x` with a concrete value for `x` is still refused:
  "the fresh variables of a `∀` premise got a value"). The renamed copies of a polymorphic binder
  are polymorphic (`note_origin`), and the kernel reads the conclusion's binders as such
  (`k_parametric_binders` of the conclusion).
- *the witness of `∃ x` has the sort of `x`*, and doesn't get a smaller one by a use (`eval_pick`,
  the kernel's `exists-elim` check): a witness of `∃ x` over everything is no number.

(Membership with a sort of its elements, `real ∈ Nat`, is dropped, todo 35: a sort never comes from a
fact. `∀ n ∈ Nat` is over the numbers where `n` has that sort -- `default real`, or a place -- and
induction applies to it only then.) Regressions: `proofs/soundness/sorts-of-sets-and-numbers.kurt`
(the junk refused, the set rules for numbers, a rule about numbers not for a set nor for every
object, extensionality for the numbers alone refused, a block result keeping its sort, a witness
not made a number), `proofs/errors/sorts.kurt`, `tests/test_sorts.py` (also the kernel: forging a
block result without its sorts, an instance of "extensionality" for a binder over the numbers).

*Experiment B1 (design B, 2026-10-18):* set.kurt has no `everything set` any more; no sort is
the sort of all objects, `set` and `real` restrictions below it (`real ⊂ set`). set.kurt declares its
set places and leaves the element places without a sort, so "extensionality"'s `$c` ranges over all
objects, and the argument above holds for a binder over the sets as for one over the numbers: `∀ x`
over the sets doesn't give `A = B` (a regression in `sorts-of-sets-and-numbers.kurt`). In the Lean
model every object is a set, so `set` restricts nothing there and every rule still holds. (`set ∈
→` and `set ∈ Pow`, the sort of the elements of a power set and of a function space, were declared
like `real ∈ Nat` and are dropped with it, todo 35: a proof that needs an element `c ∈ Pow(A)` as a
set says `set c`; the declaration form `SORT ∈ CONTAINER` and its storage are gone.)

### 8.42 Bug found and fixed: two sorts in one use of a polymorphic rule (2026-10-19)

The design (doc/kurt-spec.md §2.3) says *one sort per use*: all `$$` binders of one use of a rule
range over the same sort. The search relativized each binder on its own (`binder_target`: a `$$x`
has no sort, so every sort "fits" it), and the kernel checked each value on its own
(`k_instance`). So "existsunique-intro", `(sub $$x $a %A) ∧ ∀ $$y ((sub $$x $$y %A) ⇒ $$y = $a) ⇒
∃! $$x %A`, took its `∃! $$x` over `any` and its `∀ $$y` over `real`: with `S = {1, a}` (`a` no
number), uniqueness among the numbers gave `∃! x (x ∈ S)` among all objects, then `a = 1`, then
`false` -- from consistent facts, accepted by the kernel. A `$$y` over a sort the other one's
values don't fit (`foo` against `real`) was refused only because a `sub` then checks the sort.

Fixed in both:

- the search keeps the sort of the use in the state (`State.poly_sort`): the first `$$` binder
  matched fixes it (on either side, the goal may be the pattern), every later one must have it
  (`binder_target`); a premise's `∀ $$y` that is stripped rather than matched -- a conjunct of the
  premise (`match_all_theory`, `poly_sort_of_outer_foralls`) or the premise itself (`impl_elim`)
  -- stands for a fresh variable of that sort (the kernel already accepts such a value, §8.41), and
  `one_poly_sort` checks the eigen variables after the match;
- the kernel collects the sorts of all `$$` binders of the step (`k_poly_sorts`: the sort of a
  binder's value, else its own; a stripped outer `∀` of the premise by its fresh name, one of the
  conclusion only by a value; not the variable of a `sub`, which ranges over no sort) and rejects
  two (`tests/test_kernel.py` `test_one_sort_per_use`, a forged certificate).

Regression: `proofs/soundness/one-sort-per-use.kurt` (the attack, and the same steps over one sort).
Found while checking item 1 of dev/todo-sorts.md's handoff (in git history, a35b560); the cost the design expected (a rule
can't be used over two sorts at once) showed in no file of the suite.

### 8.43 Bug found and fixed: two readings of a binder without a sort (2026-10-19)

A binder without a sort (no declaration, no sorted place, no `default`) was read in two ways. Inside
a formula it was over `term`, the objects without a sort (`binder_node_sorts` gave no sort, the
same as `term`). A top-level line `∀ y ...`, on the other hand, is stored without its `∀`, and its
variable, of no sort, took every value. So `T ⇒ ∀ y (¬(y ∈ Nat))`, which is consistent read over
`term`, gave the line `∀ y (¬(y ∈ Nat))` and then `¬(1 ∈ Nat)`. The same hole showed with a declared
`term y`, because `variable_sorts` dropped `term`, and with `let y`: the arbitrary `y`, of no sort,
counted as a `term` inside the block, and the result `∀ y` held for every object.

Decided (the author, 2026-10-19): one reading, *a binder without a sort is over all objects*
(`any`), inside a formula as at its top. A constant without a sort stayed a `term` -- until §8.45
removed `term`. Implemented (the `term` parts are gone with it):

- `binder_node_sorts` reads such a binder as `any` (`ANY_SORTS`), and the kernel's `k_binder_sorts`
  reads it through the same function. A student's inner `∀ x (x ∈ A ⇔ x ∈ B)` now meets
  "extensionality" without `default any`, and the witness of `∃ x` without a sort is any object.
- `term` constrains: a variable declared `term z` takes only a value of `term` (`variable_sorts`
  keeps it). A variable or a block's constant without a sort (`stands_for_any_object`) stands for
  any object and doesn't fit `term` (`sort_expr`, the kernel's `k_has_sort`).
- In the checks of "one sort per use" (§8.42), no sort counts as `any`.

Regression: `proofs/soundness/unsorted-binder-over-everything.kurt` (extensionality for an inner
unsorted `∀`, the two readings agreeing, a `term` binder taking no number, nor a `let` constant).

### 8.44 Bugs found and fixed: two gaps between the search and the kernel (2026-10-19)

Both were found by `proofs/soundness/one-sort-per-rule.kurt` and the variant of exercise 03-sets
(g). In both, the kernel rejected a step the search had accepted (a `KernelError`), so no proof was
wrong, but the file stopped.

- **"forall-cond-def" with the goal's `∀ n` over `real` and the fact's `∀ x ∈ S` over `any`.** The
  conclusion's `∀ $$w` and the goal's binder were stripped together (`conclusion_fresh`), so the
  search recorded no sort for them. `one_poly_sort` now counts a stripped binder of the conclusion
  that has a value.
- **"forall-cond-elim" with an unsorted `c` for the set-sorted `∀ X ∈ Pow(A)`.** The conclusion's
  `sub $$v $a %P` was computed before the premise gave `$$v` its sort. `sub_sorts_hold` now checks
  each `sub` of the conclusion again with the values of the whole match.

### 8.45 Bug found and fixed: `term` and narrowing (2026-10-19); `term` removed

`term` was a core sort disjoint from the user's sorts, the sort of a constant without one. But a
constant without a sort gets one by its first sorted use and is narrowed by a later one (spec
§2.4): from `term` to `real` it jumped to a disjoint sort, and a fact derived while it was a `term`
stayed. With `term z` and the consistent `H ⇒ ∀ z (¬(z ∈ Nat))`, the constant `c` got `¬(c ∈ Nat)`,
then `c + 0 = c + 0` made it a number, and `c = 1` gave `false`. Narrowing is sound only from a
bigger sort: the lines before hold for every object of it, so for those of the smaller one too.

Decided (the author, 2026-10-19): `term` is removed, with all its code (`CORE_SORTS`, the `term`
branches of `sort_expr` and `k_has_sort`, `stands_for_any_object` and the kernel's
`k_stands_for_any_object`). Every symbol without a sort is over `any` -- a constant until a use
narrows it, a variable, a binder, a block's constant: one meaning of "no sort", and narrowing
always from `any` down. `term` is an ordinary name again (lambda.kurt's sort, `lterm` for a day).
The attack, with a declared sort `foo` instead of `term`, is refused:
`proofs/soundness/core-sort-any.kurt`; the tests of §8.43 use `foo` too.

### 8.46 Decided: the first sorted use is final; and a gap of `k_bound` (2026-10-19)

Decided (the author, 2026-10-19): a constant's sort is decided by its first sorted use and doesn't
change afterwards (before, a later use at a smaller sort narrowed it). Narrowing was sound (only
from a bigger sort down, §8.45), but a sort that changes later is one more thing to keep in mind,
and "the first sorted use decides" is the simpler rule. Two consequences in the code
(`infer_line_sorts`, `commit_line_sorts`): a later use that doesn't fit is a type error with the hint
to declare the sort before the first use; and a symbol at no sorted place gets no sort yet -- not
from `default any` (which is the same as no default) -- while a real default (`default real`) still
makes a new symbol a number at its first appearance. The meet of two sorts (§10.2) is that of the
places of one line. A type error for a symbol that a fact puts in a set (`b ∈ Nat`) says that a
fact gives no sort (decision 11 of dev/todo-sorts.md). Tests: `first-use-final.kurt` (formerly
`narrowing.kurt`), `meet-of-sorts.kurt`, tests/test_sorts.py `TestFirstUseFinal`.

The differential run of the search against the kernel (`~/.cache/kurt-os/fuzz_sorts.py`, SLURM job
115524: every proof file with random sort declarations, 1728 variants) found one `KernelError`:
`real x` before `let x with P(x)` -- the kernel's `k_bound` read the condition `P x` of the result
as binding nothing, since `x` was known by its declared sort (`85f2a52` fixed this only for a
relation, `x ∈ Nat`). Now a name known only by a declared sort (no constant, no operator) is a
candidate for the bound variable with any condition (`proofs/soundness/let-of-a-declared-sort.kurt`).

### 8.47 Bugs found and fixed: two forms of "all objects", and one sort per use checked at the end (2026-10-19)

The second differential run (SLURM 115529, seed 2, 12 variants per file, 3468 runs; the first
was §8.46) found two `KernelError`s, both from one cause: "over all objects" had two forms, the
empty set of sorts and `{any}`.

- A file's own rule stored while no user sort was in use (`existsunique.kurt`'s "eu-def") read its
  binders as `{}`, a fact whose `y` the variant declared `any y` as `{any}`. The search matched
  them, the kernel's `k_equal` didn't.
- A witness declared `any c` against an existential whose variable has no sort: the kernel's
  check of the witness's sort read `{}` as "no sort to fit", not as all objects.

Fixed by one canonical form: a binder's sorts never contain `any` (`binder_node_sorts`,
`k_binder_sorts`), `{}` is all objects; the kernel's block checks read `{}` as `{any}`. The
special path of §8.43 for a renamed binder without a recorded sort (read again from its places) is
gone -- it could make a stored fact depend on the `default` of the file reading it; a renamed
binder has the sort it was stored with.

With the canonical form, a `$$` binder of "forall-cond-def" got its value through a `sub` and its
premise was compared as a whole with the fact: no matched binder recorded the sort of the use, and
the search accepted the rule over `any` and `real` at once (`one-sort-per-rule.kurt`, a
`KernelError`). The search now checks "one sort per use" at the end of every match exactly as the
kernel does (`impl_elim` with `k_poly_sorts` and `stripped_binders`), so the two can't disagree on
it.

### 8.48 Bug found and fixed: a witness of a declared sort; `∃!` over the numbers (2026-10-19)

The third differential run (SLURM 115536, seed 3, 3468 runs) found seven `KernelError`s of one
kind: a name declared `real w` (or `set`, or a sort of its own) before `pick w` from an existential
over all objects. The search took the declared sort, a number the existential doesn't promise; the
kernel's `exists-elim` check rejected it. Now `pick` refuses it (`eval_pick`: the witness's
declared sort must fit the existential's, a `TypeError` that says so). Test:
`proofs/soundness/witness-of-a-declared-sort.kurt`.

Not unsound but incomplete, also fixed: `∃! x` over the numbers wasn't derived at all, neither
from its definition nor by "existsunique-intro". The `sub` of the rule put its polymorphic `$$y`
(not yet matched) into the place of the `real`-sorted `$$x`, which the sort check of `trigger_sub`
refused; and a stripped premise `∀ $$y`, bound to a fresh variable of the use's sort, was stripped
under its old name, over all objects (`rename_outer_binders`). A polymorphic binder now passes the
`sub`'s check -- one sort per use, checked at the end of the match, gives it the sort
(`one-sort-per-use.kurt`). And a step that would use one rule over two sorts gets a hint: the fact
that says it over a bigger sort (restriction, `let`) or a smaller one (widening, `pick`)
(`restriction_hint`, `proofs/restriction-and-widening.kurt`).

### 8.49 Bug found and fixed: the bound variable of a condition with an `inline` operator (2026-10-20)

Found by the classic theorems (dev/todo.md 44). A binder with a condition binds the first symbol of
the condition as written (doc/kurt-ref.md §4.4), but `mark_bound_variables` ran after
`expand_inlines`: `∀ x >= y (P x)` was read as `y <= x` first, and with `y` new (or a variable,
`∀ x >= $a`) `y` was bound and `x` became a constant -- silently a different statement. No wrong
proof of the statement as Kurt read it (search and kernel agreed on the reading), but not the
statement as written. Now the bound variable is marked before the `inline` rewrite, in
`post_process` and in the claim of a chain. Test: `proofs/soundness/inline-condition-binds-the-written-variable.kurt`
(`>`, `>=`, `⊃`, `$a`).

### 8.50 The search weaknesses of the classics (todo 52), and three filters (todo 50) (2026-10-23)

Four changes to what the search finds, none to what the kernel accepts as a rule instance:
- `impl_elim`: a goal that is itself a `∀` (the whole line, tried in `derive_expr_as_given` after its
  stripped form failed) is matched also against the rule's conclusion *with* its outer `∀`s, not only
  without them. The certificate is an ordinary `impl` one with no `conclusion_fresh`: the kernel
  instantiates the conclusion with its binders and compares it with the goal (`k_instance`, `k_equal`);
  whether `%P` may depend on the bound variable is the kernel's reading of the rule, as for every rule
  with a binder in its conclusion ("forall-iff"). Tests: `proofs/debug/induction-over-a-forall-property.kurt`
  (also that the property stays as written: the induction over `S s c` doesn't give `∀ y S s y`).
- `conditional_rewrite`, as a last try: the latest facts with their free variables renamed to the goal's
  (`schema_renamed`), only to find the place of the rewrite; the instance and the step are searched and
  certified as before. `proofs/debug/conditional-rewrite-with-free-variables.kurt`.
- `unpack_condition`: a variable fixed by an enclosing block is no candidate for the name a `let` binds
  (as in `mark_bound_variables`). The kernel's `k_reading_changes` read a `let`'s prefix from the bare
  condition (`k_bound`), which had two variables -- a rejection; it reads it now with the block's name
  stored in the condition (`bound_condition`), as the closed block gives it and `forall-intro` checks it
  (the name new in the block). `proofs/debug/let-condition-with-a-fixed-variable.kurt`.
- Filters that only save time, each checked against what it shortcuts on every call in the tests:
  `hopeless_split` (no split of a ground disjunction's alternatives among the groups of "or-elim-k" can
  give the premises: an exact cover by the groups the implication facts allow; `test_theory_index.py`
  runs the unifier and `match_all_theory` on every split it skips), `HeadsFilter` (the tops of the
  arguments before `cannot_unify`; each rejection checked against `cannot_unify`), and `cannot_unify`
  below a `flat` operator with rigid arguments only (`test_cannot_unify.py`). The output of all proof,
  theory and lesson files is unchanged. Since 2026-10-24 (todo 50): `hopeless_split` reads a premise
  with variables too (each part below the disjunction's operator one alternative it may unify with, a
  part with a variable at its top may be any group), and `heads_clash` skips a pair of
  `unify_in_any_order` whose tops clash (`cannot_unify` without its recursion; checked against the
  unifier on every call, `test_theory_index.py`). Found 2026-10-25: `cannot_unify` took a number or a
  string against a `sub` term for a clash, though `match_against_sub` matches `1` with `sub y 1 y` --
  `cannot_conclude` then skipped a rule that fits, a false rejection (`(sum i (1, 1) i) = 1` by
  "sum-one", `proofs/debug/number-against-sub.kurt`); `test_cannot_unify.py` now checks every clash
  it says among generated terms (constants, numbers, strings, variables, `flat`/`sym` operators, an
  operator variable, a binder, `sub` terms) against the unifier. Since then a binder at the top counts
  as rigid (it unifies only with the same binder at the top, as `rigid_part` has it): in
  `hopeless_split`, and below a `flat` operator in `cannot_unify`; and `hopeless_split` unifies the parts
  of a premise with their alternatives in one state (one value per variable).
- Expressions are shared, not copied: `State.bind` keeps the value itself, `trigger_sub`,
  `replace_at_path` and the stripping of outer `∀`s copy nothing (todo 50). This rests on no
  expression being changed in place once it is built (only the parser changes its own fresh tokens);
  checked by binding every value of the proof files with a snapshot of its lists and tokens, and with
  every `deepcopy_expr` left out (12.3 million values, none changed, dev/dev-notes.md), and in
  `test_theory_index.py` `test_no_bound_value_is_changed_in_place`. The kernel keeps its copies.

### 8.51 `def` inside a block: local to it, and never in its result (2026-10-27, todo 77)

Until now `def` was refused inside `proof`, `assume`, `case`, `let` and `pick` (§8.17), for the
reason of `use`. That reason doesn't apply: a `def` postulates nothing, it is conservative by its
form (doc/kurt-spec.md §7.2). What went wrong in 2026-09 was the *escape*: `let x` / `def k iff P x`
as the last line gave `∀ x (k iff P x)`, so `k ⇔ P c` and `k ⇔ P d`, and with them `P c ⇔ P d` for
any `c`, `d`. Now a `def` is allowed in every block, and:

- **It belongs to its level.** The symbol is added as a constant of the block's level (`theory_append`
  at that level, `add_const`), the defining fact is a fact of that level. When the block closes
  (`pop_level`, also `break`, an error, the end of the file) the level is discarded with its symbol
  tables -- `pop_level` merges nothing, unlike `merge_and_pop` for a `load` -- so after the block the
  name is unknown again: `t * t = 9` after a block with `def t = 3` is about a new constant `t`, and
  a later block may `def t = 4`. A block's facts never reach an `ExportBundle` (`compute_exports`
  reads the file's own level only).
- **The result of the block doesn't mention it.** The general check of a closing block (§2) lets
  *vocabulary* symbols through (§2.1: an operator or a statement first used in the block), and a
  defined `k` (a statement) or `f($y)` (an operator) is one -- that is exactly the hole of 2026-09.
  So the defined symbols are checked separately (`no_defined_symbol` in `eval_done`, for every kind
  of block, `pick` included), and the kernel checks it on its own: `kernel_verify_block`'s
  `no_escape` counts a symbol defined by a `def` of the block (`Formula.def_symbol` of the block's
  facts) as leaked, whatever it is.

Why that suffices. Inside the block, the block's constants (a `let x`, a `pick` witness, a variable
fixed by an `assume`) are fixed objects: each model of the block's theory interprets them, and the
right side `R` denotes one value there. The theory of the block extended by `c := R` is a
conservative extension of the theory of the block (the argument of §7.2 of the spec, for that
theory): a formula without `c` that follows with the `def` follows without it. The result of the
block is its last line `L` (made into `A ⇒ L`, `∀ x L`, or `L` itself for `pick`) -- and only if `L`
has no `c`. So the block proves nothing that it couldn't prove without the `def`, and the rule that
closes it is the one of a block without a `def`. A `show` inside the block that is proved there is a
fact of the block, gone with it too.

What the old escape looks like now: `let x` / `def k iff P x` as the last line, or any last line
with `k`, is a `ProofError` ("`k` is defined in this block ..."); the same for `assume`, `case` and
`pick`, for a local function (`def f($y) = $y + x`), and when the end of the file closes the block.
A `def` of a symbol that a fact already uses -- of the enclosing levels, or of the block itself -- is
refused as at the top level (it is not new: `operator_meaning`, `add_const`). `use`, `chain`, `load`,
`inline` and the declarations of syntax stay refused in a block (spec §6.6), `use` also under
`--strict`; a `def` in a block is allowed under `--strict` and in the theories (it is conservative by
its form). Tests: `proofs/soundness/def-in-a-block-escapes.kurt` (each escape inside `expect`, and the
refusals), `proofs/debug/def-in-a-block.kurt`, `proofs/debug/def-in-a-block-logic.kurt`,
`tests/test_def_in_block.py` (the kernel alone rejects a result with a defined statement; `--strict`;
a loaded file; the hover, the documents, `--lean`).

What is trusted, as before (doc/kurt-kernel.md §7): the kernel does not check the *form* of a `def`
again. For the kernel a `def` is a fact of the theory like a `use` (`k_known`: it is in the theory
of the level), so it trusts `eval_def`'s conditions (new symbol, distinct variables on the left, no
other variables on the right, no recursion). What the kernel does check of a block's `def` is its
scope: the defining fact is a fact of the block's level only (`k_known` looks in the levels from the
step's), and the result of the block doesn't mention the symbol.

### 8.52 Several conditioned quantifiers in one line (2026-10-30, todos 81, 82; plan step 4b)

A fact `∀ x ∈ V ∀ y ∈ V P` takes one "forall-cond-elim" per `∀` (logic.kurt: one rule application per step). When a line does not
follow in one step, `nested_conditioned_elim` looks for a fact with two or three nested conditioned `∀`s whose body fits the line (the
variables of the layers as pattern variables, `unify_exprs_with_patterns`), takes the value of the first one, derives the instance of the
rest (`∀ y ∈ V P[a/x]`) -- an ordinary search, one "forall-cond-elim" from the fact and the condition `a ∈ V`, which must be known --
adds it as a step of its own (`17a`, as `multi_rewrite` does for a line that rewrites several places), and derives the line again,
now from it (for three layers the same once more). Nothing is added to the search's power beyond what a user could write line by line:
each step has its certificate, and the kernel is unchanged and checks them (a missing condition makes the first derivation fail, and the
steps taken are removed again). Bounded by `NESTED_CONDITIONED` (three layers) and tried after the one-step search and the rules failed.
The failure message (`nested_conditioned_hint`) names the fact, the number of steps and the conditions that are not known; it is a
diagnostic only. Tests: `proofs/debug/nested-conditioned-forall.kurt`, `tests/test_nested_conditioned.py`.

### 8.53 Bug found and fixed: `calc` proved `¬(0 ^ 0 = 0 ^ 0)`, and from it `false` (2026-12-12, GitHub kurt-lang issue 1)

Reported from outside (Kurt 0.13.0, still in 0.14.0): with `load number` and `calc on`, `¬(0 ^ 0 = 0 ^ 0)` was accepted "by calc",
then `0 ^ 0 = 0 ^ 0` and `false`; also `0 ^ 0 ≠ 1`, and with complex.kurt `0 ^ 0 + i = 1 + i`. Two causes, in code the kernel
trusts (the kernel's `calc` calls the same `numeric_comparison_holds`). First, `gaussian_value` (the exact complex numbers, 0.11)
computed `0 ^ 0` as 1, while `calculate` leaves it open, as number.kurt and complex.kurt do (§8.17). Second, the negation branch of
`numeric_comparison_holds` asked "is the comparison computable?" with `gaussian_value` on both sides, but "does it hold?" with
`number_value` unless a side was not real -- and `number_value` has no value for `0 ^ 0`, so "computable" and "not equal" made the
negation hold. Now `gaussian_value` leaves `0 ^ 0` open, and both questions ask one test, `complex_comparable` (both sides with a
value, one not real), so "computable" and "holds" are decided by the same evaluator. The older regression
(`powers-and-big-numbers.kurt`, `x = 1` from `x = 0 ^ 0`) went through `calculate` only. Test:
`proofs/soundness/zero-to-the-zero-under-negation.kurt`.

### 8.54 Bug found and fixed: a statement variable captured a bound variable outside whose scope it also stood (2026-12-12)

Found while translating `def`s with a statement parameter to Lean (todo 125): with
`def sep(%F) ⇔ ∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ sub $p y %F)` and `use sep(%F)`, the line
`∀ A ∃ B ∀ y (y ∈ B ⇔ y ∈ A ∧ ¬(y ∈ B))` was accepted "by sep" with `%F := ¬($p ∈ B)`, and `pick B` gave
`a ∈ B ⇔ ¬(a ∈ B)`: separation was Russell's paradox. The search and the kernel let a statement variable
take a value with any variable bound where it stood (the kernel: `allowed = bound`), so that `%A` of
"forall-elim" (`∀ $x %A ⇒ sub $x $t %A`) can be `P($x)`. But `%F` stands outside every binder too, in
`sep(%F)`: there the `B` of its value is free, in the other place it is the `B` of `∃ B`. That is the
usual side condition of a schema: now a statement variable may take a value with a variable bound by a
binder of the rule only if the scope of that binder (or of a `sub` for its variable) holds every
occurrence of it (`k_statement_scopes`, computed from the whole rule, since the kernel instantiates the
premise and the conclusion apart, and with the names its use gives the binders, `k_scope_form`: a stripped
`∀` of the premise by its fresh name, kept as a scope, which "forall-iff" needs; the search: `statement_capture_forbidden`, kept per stored rule in
`run_state.statement_scopes` and exported with the facts, checked by `may_capture_statement` in the
unifier). A variable that only `sub`s bind, as the `$p` of a `def`'s statement parameter, may always be
in the value: `sub $p y %F` computes `%F` with `y` for it, it binds nothing. "forall-elim" (`%A` in the
scope of `$x` both times) and "exists-elim" (`%B` outside the `∃`, so it can't contain its variable)
are as before. Tests: `proofs/soundness/statement-variable-captures-only-in-every-scope.kurt`,
`tests/test_kernel.py` (`test_statement_variable_captures_only_in_every_scope`, a forged value in the
conclusion and in the premise).

## 9. The kernel: every step is checked again

(Step by step, with examples and diagrams: `doc/kurt-kernel.md`.)

The search (unification, `sub` matching, stripping quantifiers, blocked and eigen variables,
dependent variables) is where almost all the bugs above were. So each step it accepts comes with a
*certificate* (`Certificate` in kurt.py), which the kernel (`kernel_verify`) checks on its own,
without any search:

- the rule is in the theory (or is one direction `L ⇒ R` of an `iff` there), and so is each fact;
- the rule's outer `∀`s are stripped with the recorded fresh names (for the premise also in the
  conclusion);
- the values are filled in *without renaming*: a value may contain a variable that is bound where
  the variable occurs only if that is meant -- a statement variable `%A` only one whose scope holds every
  occurrence of `%A` (`k_statement_scopes`, §8.54), a term variable `$T` only its own
  bound variable (`k_dependencies`, the criterion of §8.10, written again) -- then `sub` is
  evaluated with the kernel's own capture-avoiding substitution, and a condition `sub $x $v C` in a
  binder must not contain `$v` (§8.11); every value also satisfies the optional sorts declared
  for its schema variable (§8.26), and has its kind: a formula for a `%`-variable, a term for a
  `$`-variable (`k_is_statement`, §8.39), an operator for an operator variable -- a bare operator
  is no formula (`k_has_kind`, §8.40);
- the instance of the conclusion is the goal, and the instance of the premise consists of instances
  of the facts (a conjunct, a group of flat conjuncts, or the body of a `∀` with a recorded fresh
  name);
- the eigen condition: the fresh names of `∀` premises are fresh (names only the search makes,
  `$$07`/`%%07`, each once, in neither the goal nor a cited fact -- §8.33), get no value, and no
  term variable of the rule depends on them (§0, §8.9); the free variables of the goal get
  no value.

**What the kernel trusts** (since 2026-10-05), besides its own code (`kernel_verify`,
`kernel_verify_block`, the `k_*` functions):

- the parser, which turns the text into terms;
- the normal forms, `normalize_expr`: `flatten_all` (`flat`), `symmetrize_all` with
  `sort_exprs`/`canonical_key` (`sym`), and `calculate`/`calculate_normalized`/`number_value`/
  `numeric_comparison_holds` (`calc`). These are the meaning of those declarations -- they define
  when two terms are the same (the order of the arguments of a declared operator, literal
  arithmetic), like the definitional equality of a type theory. Decided not to make them checked
  steps: certificates would get much bigger, and the kernel would still need the same normal form
  to compare terms. The code is small and separate from the search;
- plain helpers (`is_forall`, `is_sub`, `deepcopy_expr`, `get_token_set`, ...), and `expr_str`,
  only for messages.

Nothing of the search: its own alpha-equivalence (`k_equal`; for the kernel, `=` and `iff` compare
in either order, since they are `sym` but keep their order for `def`), its own substitution
(`k_replace`), and its own reading of a binder's condition (`k_bound`: the variable stored with
it, §8.21; for an older form, the one variable of the condition, a renamed bound variable or a
name unknown on that level, or the left one of a relation) -- also in the block rules, for the conditions of `let` and the guard that compares a
block's readings inside and outside of it (`k_reading_changes`). `tests/test_kernel_boundary.py`
checks which functions of the module the kernel calls: none of the search, and a new one only
with a reason. `tests/test_kernel_differential.py` compares `k_equal` and `k_replace` with the
search's `equal_expr` and `capture_avoiding_replace` on generated terms.

The kernel sees the knowledge base only through `KernelEnv`: a read-only view with the lookups it
needs (symbols, declarations, the theory), each answer remembered for the whole check, so nothing
can change while a step is checked, and nothing can be changed through it
(`tests/test_kernel_env.py`). The lookups are the members of `KbReader`, the type that every
function of the kernel (and every trusted function it calls) takes for its knowledge base, and the
members `KernelEnv` has: the type checker rejects a kernel function that reads anything else, or
changes what it read, and verifies that `KernelEnv` is a `KbReader` (`pyright`; a test checks that
every member answers as the knowledge base does). Also `top-intro`, `calc` steps, `todo`, and n-ary `case-elim` have
certificates. A `case-elim` certificate contains a known general binary `or-elim` rule, a flat
disjunction, and exactly one implication from each alternative to the goal. The kernel checks the
rule's schema independently, then checks membership, count, order, antecedents, and the common
conclusion; search only selects this finite list and never asks the general unifier to combine n
premises.

The kernel checks every step, always. A step it rejects doesn't count: `KernelError` stops a file
(in the shell, only that line fails), and no `expect` can catch it. A rejection means that the
search and the kernel disagree -- a bug in one of them (so far, both disagreements found were the
kernel's: `=`/`iff` in either order, and a fact covering several flat conjuncts). So every step of
every proof file, theory and tutorial lesson in the test suite is checked by the kernel too. `tests/test_kernel.py` changes real certificates (no facts, another goal, a
rule not in the theory, a value for a goal variable, a value depending on a fresh variable, a
capture; for blocks: another result, no `∀`, not the last line, a witness that escapes) and
checks that the kernel rejects each one.

Closing a block has a certificate too, checked with the block's level (`kernel_verify_block`):

- impl-intro (`assume`, `case`): the result is `assumption ⇒ last line`;
- not-intro: the last line is `false`, the result `¬ assumption`;
- forall-intro (`let`): the result is the last line under the `∀`s of the `let`, each of whose
  variables was new in the block;
- exists-elim (`pick`): the fact about the witness is the body of the existential fact it was
  picked from, with the witness (new in the block) for the bound variable, and the result is the
  last line;
- and for each: no individual constant of the block occurs in the result.

`.kurtc` files store the certificates of a checked file, to skip the search the next time: each
stored certificate is rebuilt against the facts as they are then (its canonical names aligned
with the current goal, rule and facts), and has to pass the kernel; otherwise the search runs.
A forged `.kurtc` (`tests/test_kurtc.py`: the right hash, a certificate claiming `B` from `A` and
`B ⇒ A`) is rejected by the kernel, and the claim then fails as it should.

Decided (2026-10-06): when a schema variable may depend on a bound variable is decided by the
form of the rule, by the criterion of §8.10 -- not declared in the rule (like Isabelle's `?T i`),
nor by Metamath's distinct-variable conditions. It is conservative, the kernel checks it, and no
theory has needed more; a theory that does would reopen the question.

## 10. Order-sorted logic: what it is, and how its soundness is checked

Kurt's sorts make it an *order-sorted* first-order logic: the sorts form a partial order (the
subsorts), a value of a sort fits wherever a bigger sort is required, and rules can be stated for
every sort at once (`$$x`). This section says what that means, which conditions make it sound, and
where each condition is enforced and tested. It answers the checklist of
2026-10-19 (`dev/todo-order-sorted.md`, in git history); the normative text is doc/kurt-spec.md §2, and the argument that the
kernel's checks are sound under these conditions (the models, each check, polymorphic rules,
stability) is doc/kurt-kernel.md §8.

### 10.1 The logic

- **Sorts.** `prop` (the formulas), the core sort `any`, and the user's sorts (`sort set real`:
  `real ⊂ set`). `any` is above every sort but `prop`, and the sort of every symbol without one.
  The subsort relation has no cycle.
- **Every symbol has one sort.**
  - A constant gets its sort from a declaration, the `default`, or its first sorted use (the meet
    of its places in that line), and that sort is final; before it, it is any object, `any`.
  - An operator position gets its sort from a declaration or its first use.
  - A variable or bound variable gets it per formula, from its places, else from the `default`,
    else `any`. A binder without a sort is over all objects, inside a formula as at its top (§8.43).
- **Fitting.** A value of sort `S` fits a place of sort `T` iff `S = T`, `S ⊂ T` (transitively), or
  `T = any`. A sort is never inferred from a fact: `x ∈ Nat` says nothing about the sort of `x`.
- **Polymorphic rules.** A rule whose bound variables are written `$$x` is a *schema over sorts*:
  for each sort `σ`, its instance with all `$$` binders over `σ`.
- **The models.** Each sort is a non-empty set of objects:
  - `D_T ⊆ D_S` for `T ⊂ S`, and `D_any` is all objects;
  - `∀ x:S φ` holds iff `φ` holds for every object of `D_S`;
  - a rule holds iff each of its instances holds in every model.

  In the Lean export the objects are `ZFSet` (Mathlib) or an opaque `Obj`, and the numbers are the
  reals embedded into the sets. That is one model of all the theories.

### 10.2 What makes it sound, and where it is enforced

Order-sorted logic is sound when these conditions hold. Each is enforced twice: by the search,
which finds a step, and by the kernel, which checks every step again without search (§9). Each is
also tested by a file that must be rejected.

1. **Every symbol has a sort, and "no sort" has one meaning: `any`.**
   - A binder without a sort is over `any` (`binder_node_sorts`, which the kernel's
     `k_binder_sorts` uses too; a renamed binder is read the same way).
   - A value without a sort fits only where `any` or no sort is required (`sort_expr`,
     `k_has_sort`), so a fact about a sort is about nothing without one.
   - A constant's first sorted use is final (§8.46): the only change of its sort is from `any`
     (no sort yet) to that one, and the lines before stay valid, since they hold for every object
     (§8.45: a sort disjoint from the others for the symbols without one made this unsound).
   - Tests: `unsorted-binder-over-everything.kurt`, `core-sort-any.kurt`, `first-use-final.kurt`;
     §8.43, §8.45, §8.46.
2. **Well-sorted substitution.** Every value put in for a variable fits its sort.
   - The search checks this when it binds (`variable_sorts_allow`), when it computes a `sub`
     (`trigger_sub`), and with the values of the whole match (`sub_sorts_hold`, §8.44). The kernel
     checks it with its own reading (`k_evaluate`, `k_has_sort`, `k_instance`).
   - Tests: `sorted-substitution.kurt` (facts, rules used backwards, `=`, chains, `pick`, `assume`),
     `sort-of-a-sub-fixed-later.kurt`, `sorts-of-sets-and-numbers.kurt`, `tests/test_kernel.py`
     `test_sorted_schema_value_is_checked_by_kernel` (a forged certificate).
3. **Binders are the same only over the same sort.** `∀ x` over the numbers is not `∀ x` over all
   objects (`equal_expr`, `k_equal` with `k_binder_sorts`).
   - A block's result keeps the sorts of its constants (`block_result_sorts`).
   - A witness has the sort of its existential (`eval_pick`, the kernel's `exists-elim`).
   - Tests: `sorts-of-sets-and-numbers.kurt`, `tests/test_sorts.py` `TestBlocksKeepTheirSorts`,
     `tests/test_kernel_differential.py`.
4. **A polymorphic rule is used at one sort per use.** All `$$` binders of one step range over the
   same sort: matched (`binder_target`), stripped from a premise (`poly_sort_of_outer_foralls`,
   `impl_elim`), or stripped from a conclusion with a value (`one_poly_sort`); `State.poly_sort`
   holds the sort. In the kernel: `k_poly_sorts`.
   - Tests: `one-sort-per-use.kurt` (the attack that proved `false`), `one-sort-per-rule.kurt`
     (every rule of logic.kurt with more than one `$$` binder), `tests/test_kernel.py`
     `test_one_sort_per_use`; §8.42.
5. **A `$$` variable occurs only where the sort doesn't matter.** That is its binder, a `sub`, and a
   side of `=`. Not in `$$c ∈ $a`: extensionality over the numbers alone proves `∅ = {∅}`. The search
   checks it where the rule is stated (`check_poly_marks`, `parametric_binders`), the kernel when the
   rule is used (`k_parametric_binders`). Test: `poly-variables.kurt`; §8.41.
6. **Each polymorphic rule holds for every sort.** This is the theory author's claim, checked by Lean.
   - `kurt --lean` exports logic.kurt's 13 rules as theorems about an opaque type `Obj`, and Lean
     proves each one (`tests/test_export_lean.py`
     `test_every_rule_of_the_logical_theories_is_proved`). A theorem about an opaque type holds for
     every type, so for every sort and for each of its subsorts; none needs `Nonempty`.
   - set.kurt's "separation" is proved over `ZFSet` with Mathlib.
7. **Sorts are non-empty.** `∀ x A ⊢ A` and "exists-intro" need an object in every sort. This is a
   model obligation (spec §2.3), not checked. In the Lean export every user sort is `Obj` or a type
   with elements (`ℝ`).
8. **Regularity and meets.** Every term has a least sort: an operator position has one sort, or
   several signatures in one chain on the same places (overloading, stage 1: the least sort of an
   application is the smallest signature its arguments fit, doc/kurt-kernel.md §8.5), and a
   constant's uses meet in the greatest sort that fits all of them: one of them, else their one
   greatest common subsort (`sort_meet`). Without one it is a type error. Tests: `meet-of-sorts.kurt`
   (the diamond), `overload-complex.kurt` (the least sort, a law of the reals not used for a complex
   number).
9. **The reading is stable.** A formula means the same each time it is read: a stored fact keeps
   its binders' sorts (recorded when it is stored), an operator's place gets no sort after its first
   use, a constant's sort is final after its first sorted use. The kernel reads the sorts rather than recomputing them, which
   is safe because of this (doc/kurt-kernel.md §8.4). Test: `stable-reading.kurt`.
10. **Sorts across `load`.** A `default` doesn't cross `load`, the sorts it gave do. A loaded
   symbol's sort is its file's, and conflicting declarations and subsort cycles are refused
   (`validate_against_loader`). Tests: `sorts-across-load.kurt`, `first-use-final.kurt`.

### 10.3 What is derived, not a rule

- **Restriction** (`∀ x:S P ⊢ ∀ y:T P` for `T ⊂ S`) is a `let` with "forall-elim".
- **Widening** (`∃ x:T P ⊢ ∃ y:S P`) is a `pick` with "exists-intro".
- The converse directions are refused (`proofs/restriction-and-widening.kurt`).
- A polymorphic rule used over two sorts at once is refused even where that use would be valid (a
  restriction inside "forall-cond-def"). It takes two steps instead. That is the cost of condition 4.

### 10.4 How we know: the checks, layered

1. **Two implementations.** The search finds a step with its certificate, and the kernel checks it
   with its own code (§9). A disagreement is a `KernelError`, which stops the file and fails the
   suite. Each case found (§8.42, §8.44) became a test and a fix in the search.
2. **Adversarial files.** `proofs/soundness/` has one file per condition, each written to fail
   before the fix (checked against the code before it). Every file under `proofs/` is a test case
   (`tests/test_kurt_proofs.py`).
3. **Forged certificates.** `tests/test_kernel.py` changes real certificates (another sort, another
   value) and asserts that the kernel rejects them, independently of the search.
4. **Differential tests.** `tests/test_kernel_differential.py` compares the kernel's
   alpha-equivalence and substitution with the search's on random terms with binders.
5. **Lean.** The rules of the theories are proved in Lean (condition 6), and whole proofs are
   exported and checked (`kurt --lean`, with Mathlib for the numbers and sets): a translation into
   one model.
6. **A semantic oracle** (`scripts/oracle_sorts.py`, `tests/test_oracle_sorts.py`). Every step the
   kernel accepts with a rule of logic (propositional.kurt, logic.kurt, equality.kurt: valid in every model)
   is an instance of it, so the instance itself, as the kernel builds it (`k_instance`), must be valid.
   The oracle checks that in random small order-sorted models (1 to 3 objects, each sort a non-empty
   subset respecting the subsorts, the symbols at random). It is independent of both the search and
   the kernel's checks; on the code before 0ff9399 it finds the counterexample to "existsunique-intro"
   over `any` and `real` (§8.42) by itself. Since 2026-10-20 it checks steps with arithmetic,
   the calculator's steps (`calc`, `calc-fact`) among them, in a model of exact arithmetic (the
   rationals). It skips a quantifier over the numbers in a step with arithmetic, `flat`/`sym` operators
   other than the logical ones and the calculator's (their normal forms are laws, not modelled), other
   binders, vectors and matrices and complex numbers.

### 10.5 What is not checked (yet)

- Non-empty sorts (condition 7) are assumed.
- A sort without a constant is not warned about.
- The oracle (§10.4, 6) checks the instances of the rules of logic and the calculator's steps
  only, in small models, and not the steps it skips (§10.4, 6). The rules of the other theories are axioms
  (or proved in Lean); their instances follow by the same instantiation, which the oracle checks.
- Incompleteness:
  - one use of a rule over two sorts (§10.3);
  - no retracts: a fact `b = 3` doesn't make `b` a number, by design.

## 11. The theories' axioms: the audit (2026-10-20, dev/todo.md 11)

The kernel checks that every step follows from the facts; it can't check that the facts are true.
The facts that no proof stands behind are the `use`s of the theories that come with Kurt. This
section accounts for every one of them. `python3 scripts/axiom_audit.py` lists them (`--list` the
ones without a Lean proof); its table, 2026-10-20:

| theory | `use` | proved in Lean | `def` | theorems | without a proof |
|---|---|---|---|---|---|
| propositional, logic, equality | 17, 13, 2 | all | | 5 | -- |
| set | 15 | all | 2 | 7 | -- |
| finite (2026-10-24) | 1 | all | 9 | 38 | -- |
| numbers, natural, integer, rational | 76, 12, 6, 5 | all | 4 | 29 | -- |
| complex (2026-10-23) | 44 | all | | | -- |
| analysis, continuity, derivative, sequences | 41, 4, 22, 13 | all | | | -- |
| integral | 15 | 14 | | | `integral-riemann` |
| group | 0 | | 7 | 15 | -- |
| vectorspace | 0 | | 4 | 20 | -- |
| modal | 27 | all | | 1 | -- |
| field | 17 | all | | 24 | -- |
| lambda (2026-11-26) | 24 | all | | | -- |

How each kind is accounted for:

- **Proved in Lean** (`lean "label" TACTIC`): the rule is a theorem in the model of the Lean export.
  - propositional, logic and equality hold in Lean's logic for an arbitrary type.
  - set and the theories of numbers hold in Mathlib's ZF sets with the reals embedded (`lean Obj
    ZFSet`, `lean real ℝ`).
    finite.kurt's one rule, "nat-number" (an element of `Nat` is a number: `x ∈ Nat ⇒ ∃ k (k =
    x)`), holds there since `Nat` is the set of the embedded natural numbers; everything else of
    finite.kurt is a `def` or a theorem.
  - modal holds in Kripke semantics (`lean Obj ((Nat → Nat → Prop) → Nat → Prop)`): a formula is a
    property of the worlds under an accessibility relation, `⊢ A` truth in every world of every
    reflexive frame. All 27 rules of logic T are proved there (2026-10-20; before, all 27 were bare
    axioms), so the theory has a model and is sound for reflexive frames.
  - field holds in the reals (2026-10-20): `K` is the set of the reals embedded into the sets, `0`
    and `1` the embedded ones, and the operations are Lean definitions (`lean _+_ def ...`) that
    decode their arguments (`k_dec`, the inverse of `k_emb`), compute in ℝ and embed the result --
    so `+` is associative and commutative and `·` associative on all objects, as field.kurt's `flat`
    and `sym` say. Lean proves all 17 axioms and checks the translation of the 24 theorems.
  - complex holds in Mathlib's `ℂ` (2026-10-23, todo 48; `lean complex ℂ`), in the same sets: a complex
    number is embedded by `k_embC`, a real one as its real part is (`k_emb`), every other one above the
    reals -- so a real *is* the complex number it is, as `real ⊂ complex` says, and `Real ⊂ Complex`
    is a theorem. An overloaded operator is one function of the objects (decision 19): its Lean
    meaning is chosen by the least sort of each occurrence, which is sound only because the complex
    profile agrees with the real one on reals -- `+ - * /` by Mathlib's casts (`Complex.ofReal_add`,
    ...), `^` by its definition `k_cpow` (the real power `Real.rpow` on two reals, `cpow` otherwise;
    `cpow` alone would differ from `rpow` at a negative base). All 44 rules are proved there.
  - lambda (2026-11-26, todo 98): the clauses of inductively defined relations, in two notations
    (typing `Γ ⊢ M : A` / `has Γ M A`, beta reduction `↦`, evaluation `⇝`, `value`). In Lean
    (`lean has inductive`, plain Lean, no Mathlib) each relation is an inductive predicate whose
    constructors are exactly its clauses, so it is the least relation closed under them and every
    clause is a theorem. The terms, types and contexts stay opaque constants, as in Kurt; a named
    term `λ x M` is a constant applied to `fun x => M` (higher-order abstract syntax), and `sub x N
    M` is that function applied to `N`. A `use` with the relation in a premise other than as an
    atom (`¬`, `∨`) would be no constructor; lambda.kurt has none.

  `tests/test_export_lean.py` (`THEORIES_WITH_A_MODEL`, `LOGIC_THEORIES`, `PLAIN_LEAN_THEORIES`) fails if a rule loses its
  proof. Where Mathlib is set up, Lean checks the proofs too.
- **Defined, not assumed** (`def`, checked conservative, doc/kurt-spec.md §7): group.kurt and, since
  2026-10-20, vectorspace.kurt. `vectorspace($V)` is the conjunction of three defined parts
  (closure, the laws of `+`, the laws of `·`), and its 13 former axioms are theorems proved from
  them, "vectorspace-intro" included. (Lean doesn't check vectorspace.kurt's own export: the
  translation of the and-eliminations from the twelve-part premise of "vectorspace-intro" runs out
  of time -- a limit of the translation, dev/todo.md 41; Kurt's kernel checks the proofs.)
- **Axioms with a justification**, not proved:
  - *integral.kurt* "integral-riemann": true (the Riemann sums of a continuous function on `[a, b]`
    converge to its integral), but not in Mathlib in this form; it stays an axiom
    (`STAY_AXIOMS` in tests/test_export_lean.py).

The defining axioms labelled `...-def` that are `use`s and not `def`s say why in a comment next to
them (lab notes, 2026-10-08). The numeric counterexample checks the item asked for are superseded
by Lean: every algebraic identity of the theories of numbers is proved for the reals.

## How to extend this

New adversarial cases belong in `proofs/soundness/`, following the existing
files' pattern: a comment explaining what property is being tested and why
it matters, then `expect "KIND" "TEXT"` around the failure -- or around a
`load` of a helper file in `proofs/soundness/helpers/` for a failure only a
whole file can make (see `tests/how-to-write-test-proofs.md`). Update this
file alongside any new finding.
