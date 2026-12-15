# Kurt's kernel, step by step

This document explains how Kurt checks a proof a second time, with the kernel: what a step's
certificate is, what the kernel does with it, and why that makes the result trustworthy. It is the
long form of `doc/kurt-soundness.md` §9, with examples. Every output below is what Kurt printed
for the example, not made up. The same kernel is read as code, function by function, in
`doc/kurt-kernel-code.md`, where each chunk is cited from kurt.py and a test keeps it the code.

## 1. Two parts: the search and the kernel

Kurt has to find a proof of each line: which rule, which facts, which values for the variables.
That is the *search* (`derive_expr`, `impl_elim`, unification, `sub` matching, stripping
quantifiers, ...). It is large and fast, and it is where the soundness bugs of Kurt were found
(`doc/kurt-soundness.md` §0-§8).

So the search doesn't decide. For each step it accepts, it hands over a *certificate* with the
rule, the facts and the values. The *kernel* (`kernel_verify`) checks the certificate on its own,
without any search. It fills in the values, compares, and says yes or no.

```mermaid
flowchart LR
    L["a line of the .kurt file"] --> S["search<br/>(untrusted, large)"]
    S -->|"a certificate:<br/>rule, facts, values"| K["kernel<br/>(trusted, small)"]
    K -->|accepted| F["the line is a fact"]
    K -->|rejected| E["KernelError:<br/>the file stops"]
    S -->|"nothing found"| P["ProofError"]
```

Many proof assistants are built in this way. Only a small, fixed piece of code can make a fact,
and everything else must go through it. A bug in the search can then make Kurt fail to find a
proof, or find a slow one, but not accept a wrong one, unless the kernel has the same bug. The proof
is checked by a program small enough to be read by hand. The kernel of Kurt is about 600 lines
(`kernel_verify`, `kernel_verify_block` and the `k_*` functions), and the search many thousands.

The kernel checks *every* step, always, not only in a test or with an option. A step it rejects
doesn't count. A `KernelError` stops the file (in the shell, only that line fails), and no `expect`
can catch it. A rejection means that the search and the kernel disagree, which is a bug in one of
them, to be reported.

## 2. What a certificate contains

A `Certificate` (kurt.py) has:

| field | what it is |
|---|---|
| `kind` | `rule` (most steps), or `top`, `calc`, `calc-fact`, `todo`, `case-elim`, or a block rule (`impl-intro`, `not-intro`, `forall-intro`, `exists-elim`) |
| `goal` | the line to prove |
| `fixed` | the free variables of the goal: they stand for anything, so they get no value |
| `rule` | the fact or rule used -- a formula of the theory |
| `form` | how the rule is read: `fact` (the goal is an instance of it) or `impl` (premise ⇒ conclusion) |
| `expr` | the rule as read: the formula, or one direction `L ⇒ R` of an `iff` |
| `values` | a value for each variable of the rule (`$x := c`, `%A := P $x`) |
| `facts` | the facts that match the parts of the premise |
| `premise_fresh`, `conclusion_fresh`, `fact_fresh` | the fresh names the search used for the outer `∀`s it stripped |
| `block` | for closing a block: the block's level |

The command `cert N` shows the certificates of line N, and `kurt FILE.kurtc` shows all of them
(§6). The simplest example is modus ponens:

```
prop A, B
use A implies B
use A
B
```

```
   4  B                                         ; by 2(3)
```

```
line 4: B
  goal:      `B`
  rule:      `A implies B` (line 2)
  read as:   premise ⇒ conclusion
  premise:   `A` (line 3)
  kernel:    checked
```

The reason that Kurt prints, `by 2(3)`, is the certificate in short. It is the rule of line 2,
applied to the fact of line 3.

## 3. What the kernel checks for a rule

For a certificate of kind `rule`, `kernel_verify` does this, in order:

```mermaid
flowchart TD
    A["the rule and each fact<br/>are in the theory"] --> B["only variables get values;<br/>none of the goal's (fixed)"]
    B --> C["each value has the sort<br/>declared for its variable"]
    C --> D["strip the rule's outer ∀s<br/>with the recorded fresh names"]
    D --> E["the fresh names of ∀ premises get no value,<br/>and no value depends on them (eigen condition)"]
    E --> F["fill in the values (no renaming),<br/>evaluate sub capture-avoiding"]
    F --> G["instance of the conclusion = goal"]
    G --> H["instance of the premise =<br/>instances of the facts"]
    H --> OK["accepted"]
```

1. *The rule and the facts are known.* Each is a formula in the theory at this point
   (`k_known`), not a copy that looks like one. An `iff` may be used in one direction.
2. *Values only for variables, not for those of the goal.* A constant never gets a value. A free
   variable of the goal stands for anything, so it must stay as it is.
3. *Sorts.* A value satisfies the sorts declared for its schema variable (`k_has_sort`).
4. *Stripping `∀`s.* A rule `∀ x (P x ⇒ Q x)` is used without its `∀`. The search renamed `x` to
   a new name, and the certificate says which. The kernel strips with exactly those names.
5. *The eigen condition.* A premise `∀ y P y` must hold for *every* `y`. So its name is new: one
   that only the search makes, `$$07`, named once, not fixed by a block, and in neither the goal
   nor a cited fact. It is not a constant `c`, which would make "for all" out of "for `c`". The
   name gets no value, and no term variable of the rule may depend on it. This is the condition
   that `doc/kurt-soundness.md` §0 is about.
6. *Filling in.* The values are put in *without renaming* (`k_instantiate`). A value may contain a
   variable bound at its place only where that is meant. A statement variable `%A` may contain one
   whose scope holds every occurrence of `%A` (`k_statement_scopes`), and a term `$T` only its own
   bound variable (`k_dependencies`). Then each `sub $x $a T` is evaluated by the kernel's own
   substitution without capture (`k_replace`).
7. *The conclusion is the goal*, up to renaming bound variables (`k_equal`).
8. *The premise is covered by the facts.* Each part of it is an instance of a fact, or a
   conjunction of such parts, or a `∀` whose body is one, with a recorded new name.

The examples below show these checks on certificates that Kurt printed: a fact, a rule with values,
a rule with `∀`, a premise with `∀` and a `sub`.

### 3.1 A fact: the goal is an instance

```
load equality
const a, b
use a = b
b = a
```

```
line 4: b = a
  goal:      `b = a`
  rule:      `a = b` (line 3)
  read as:   a fact, the goal is an instance of it
  kernel:    checked
```

No premise, no facts. `b = a` is `a = b` because `=` is symmetric: both are the same term in the
normal form (§7).

### 3.2 A rule of a theory, with values

```
load propositional
prop A, B
use A and B
A
```

```
line 4: A
  goal:      `A`
  rule:      `(%A and %B) implies %A` (propositional.kurt:76 "and-elim")
  read as:   premise ⇒ conclusion
  values:    %A := `A`
             %B := `B`
  premise:   `A and B` (line 3)
  kernel:    checked
```

The kernel fills in `%A := A` and `%B := B`. The conclusion is `A`, the goal, and the premise is
`A and B`, the fact of line 3.

### 3.3 A rule with `∀`

```
load logic
var x
use ∀ x (P(x) implies Q(x)) "pq"
use P(c)
Q(c)
```

```
line 5: Q(c)
  goal:      `Q c`
  rule:      `(P x) implies (Q x)` (line 3 "pq")
  read as:   premise ⇒ conclusion
  values:    x := `c`
  premise:   `P c` (line 4)
  kernel:    checked
```

The rule of line 3 is stored with the schematic `x`, so the kernel only fills in `x := c`. The
premise is then `P c`, the fact of line 4, and the conclusion `Q c` is the goal.

### 3.4 A premise with `∀`: the eigen condition

```
load logic
use ∀ y P(y)
use (∀ y P(y)) implies C
C
```

```
; line 4:
; goal:      `C`
; rule:      `(∀ y1 (P y1)) implies C` (line 3)
; read as:   premise ⇒ conclusion
;            the `∀` of the premise with the fresh y2, which get no value
; values:    y3 := `y2`
; premise:   `P y3` (line 2)
; kernel:    checked
```

The premise `∀ y1 (P y1)` is stripped with the fresh `y2`, and `P y2` must be an instance of the
fact `P y3` of line 2 -- which holds for any `y3`. `y2` itself gets no value: had the search given
it one (say `c`), the kernel would reject the step, since `P c` doesn't give `∀ y P y`.

### 3.5 `sub`: substitution, without capture

```
load logic
const c
use P(c)
∃ y P(y)
```

```
; line 4:
; goal:      `∃ y (P y)`
; rule:      `(sub $x $a %A) implies (exists $x %A)` (logic.kurt:31 "exists-intro")
; read as:   premise ⇒ conclusion
; values:    $a := `c`
;            %A := `P $x`
; premise:   `P c` (line 3)
; kernel:    checked
```

The conclusion `exists $x (P $x)` is the goal up to the name of the bound variable. The premise
`sub $x c (P $x)` is evaluated by the kernel to `P c`, the fact of line 3. The statement variable `%A` may
contain the bound `$x`, since both of its occurrences are in the scope of `$x` (the `∀` and the `sub`);
a term variable `$T` couldn't (§3, step 6).

## 4. The other kinds of steps

### 4.1 `true` and `calc`

```
load propositional, number
true
calc on
2 + 3 = 5
use x = 2 + 3
x = 5
```

```
line 2: true
  goal:      `true`
  by:        "top-intro"
  kernel:    checked

line 4: 2 + 3 = 5
  goal:      `5 = 5`
  by:        calc, computing the comparison
  kernel:    checked

line 6: x = 5
  goal:      `x = 5`
  by:        calc, from `x = (2 + 3)` (line 5), which computes to the goal
  kernel:    checked
```

A step `top` is accepted only for the goal `true`. A step `calc` is accepted only if the
comparison of numbers holds after computing (`numeric_comparison_holds`), and `calc-fact` only if a
known fact computes to the same term as the goal.

With complex.kurt (`builtin i imaginary`), the computation includes exact complex numbers. An
expression of numbers, `i` and the operations of the calculator has a value `re + im * i` with
rational parts (`gaussian_value`). The function `calculate` writes it in one form (`gaussian_expr`,
so `5 + 5 * i`, and `i * i` is `-1`), and `numeric_comparison_holds` compares such values for `=`
and `≠`. It is the same code in the search and the kernel, like the rest of the normalization (§7),
and every operation of it is exact arithmetic on fractions. A power is computed only with an
exponent from 0 to 64, and not `0 ^ 0`, which the theories leave open. A division is computed only
by a number that is not zero. A negated comparison holds only if the comparison was computed by the
same evaluator that finds it false (soundness §8.53).

### 4.2 `case`: n alternatives

```
load propositional
prop A, B, C
use A or B
use A implies C
use B implies C
show C
proof
    case A
        C
    case B
        C
qed
```

```
line 12: qed
  ...
  goal:      `C`
  by:        n-ary case elimination
  rule:      `((%%31 implies %%32) and (%%33 implies %%32) and (%%31 or %%33)) implies %%32` (propositional.kurt:82 "or-elim")
  split:     `A or B` (line 3)
  cases:     `A implies C` (line 8-9)
             `B implies C` (line 10-11)
  kernel:    checked
```

The kernel checks that the rule is the general binary `or-elim` of the theory, that the first fact
is a disjunction, and that there is exactly one implication per alternative, in order, each from
its alternative to the goal. The search only chooses this list. It never asks the unifier to
combine n premises at once.

### 4.3 `todo`

The line `todo A or B` is admitted without proof. Its certificate says so, and the file is then
"almost checked" (`Proof almost checked: 1 todo.`), never "checked". The kernel checks nothing for
such a step, and the admitted fact shows up in the foundation of every result that uses it.

## 5. Closing a block

A block (`assume`, `case`, `let`, `pick`) gives a new fact when it closes. Its certificate names
the block and its last line, and `kernel_verify_block` checks it against the block's own level:

```mermaid
flowchart LR
    subgraph block["the block (its own level)"]
        H["assume A / let z / pick w with P w"] --> D["... lines ..."] --> LL["last line"]
    end
    LL --> R["the result, in the enclosing level"]
    R -.->|"no constant of the block<br/>occurs in it"| R
```

| block | rule | the result must be |
|---|---|---|
| `assume A` (or `case A`) | impl-intro | `A ⇒ last line` |
| `assume A`, last line `false` | not-intro | `¬A` |
| `let z` | forall-intro | `∀ z (last line)`, with `z` new in the block |
| `pick w with P w` | exists-elim | the last line; `P w` is the body of a known `∃ y P y` with `w` for `y`, and `w` new in the block |

For each kind, no individual constant of the block occurs in the result (`no_escape`). The
witness of a `pick` never occurs in it, and neither does a symbol that a `def` of the block defined,
since a `def` inside a block is local to it (`doc/kurt-soundness.md` §8.51). The line `let x` with
`def k iff P x` as the last line would give `∀ x (k iff P x)`, and `k` is a statement, which the
check of the individual constants lets through.

```
load propositional, logic
prop A, B, C
use A implies B
use B implies C
assume A
    B
    C
```

```
   5  assume A                                  ; open block with assumption
   6      B                                     ; by 3(5)
   7      C                                     ; by 4(6)
      A implies C                               ; 5-7 by impl-intro
```

```
  goal:      `A implies C`
  by:        "impl-intro", closing the block `assume A`
  last line: `C` (line 7)
  kernel:    checked
```

`let` and `pick`, in the same file (lines 8-15):

```
use ∀ y P(y)
use ∀ y (P(y) implies Q(y))
let z
    Q(z)
use ∃ y P(y)
use ∀ y (P(y) implies C)
pick w with P(w)
    C
```

```
  goal:      `forall z (Q z)`
  by:        "forall-intro", closing the block `let z`
  last line: `Q z` (line 11)
  kernel:    checked

  goal:      `C`
  by:        "exists-elim", closing the block `pick w`
  picked:    `P w` from `∃ y (P y)` (line 12)
  last line: `C` (line 15)
  kernel:    checked
```

The certificate of closing a block is listed under the line at which the block closed, which is
the next line of the file.

## 6. Certificates on disk: `.kurtc`

After a file is checked, Kurt writes its certificates next to it, as `FILE.kurtc`. This is a JSON
file with the SHA-256 of the source, the version of Kurt, and per line the rule, the facts by file,
line and term, the new names and the values. The next run uses them to skip the search:

```mermaid
flowchart LR
    C[".kurtc: a hint<br/>for this line"] --> R["rebuild the certificate<br/>with the facts as they are now"]
    R --> K{"kernel"}
    K -->|accepted| F["the line is a fact<br/>(no search)"]
    K -->|rejected| S["the search runs,<br/>as without .kurtc"]
```

A stored certificate is only a *hint*. It is rebuilt against the theory as it is now, so the rule
and the facts must be there, at their lines, with their terms. It must pass the kernel, like a
certificate from the search. If anything is off, because the file changed, a theory changed or the
`.kurtc` was edited, the hint doesn't work and the search runs. The result is the same as without
`.kurtc`.

A forged certificate: the file

```
prop A, B
use A
use B implies A
B
```

with a `.kurtc` of the right hash that claims `B` by the rule `B implies A` from the fact `A`. The
kernel rejects it (the conclusion of the rule is `A`, not `B`), the search runs, and finds
nothing:

```
ProofError: can not derive `B`
```

The test `tests/test_kurtc.py` checks this. It is the design rule of Kurt that *the `.kurt` file
is the only source of truth*. Anything Kurt writes is either Kurt source that is checked again, or
hints that the kernel checks again, never a second copy of facts that is believed on its own. The
command `kurt FILE.kurtc` shows the stored certificates in readable form, and `kurt --no-kurtc`
neither reads nor writes them.

## 7. What is trusted, and what isn't

The kernel can only be as right as what it relies on. Besides its own code, that is:

- *The parser*, which turns the text into terms. A wrong parse gives a wrong statement that is
  then proved correctly, and the kernel can't see that.
- *The normal forms* (`normalize_expr`): `flat` (regrouping), `sym` (the order of the arguments)
  and `calc` (literal arithmetic). They define when two terms are the same, like the definitional
  equality of a type theory. They are small and separate from the search.
- *The axioms of the theories.* A `use` adds a fact without proof. The kernel checks that a step
  follows from the facts, not that the facts are true. A wrong `use` (`use 1 = 2`) makes everything
  provable. The theories that come with Kurt are reviewed, and under `--strict` (for grading) a
  file may not contain `use`, `todo` or `chain` outside the trusted theories.
- *`def`*: a definition is a new fact too. Kurt accepts only forms that are conservative, where the
  left side is the new symbol applied to distinct variables and the right side has no other
  variables. So a definition adds no new truths about the old symbols (`doc/kurt-soundness.md`
  §8.17). The kernel doesn't check that form again, since for the kernel a `def` is a fact of the
  theory, like a `use`. Inside a block, a `def` is local to the level of the block. What the kernel
  checks of it is the scope. Its fact is found only from the level of the block (`k_known`), and the
  result of the block doesn't mention the symbol (`no_escape`, §8.51 of the soundness notes).
- *Plain helpers* (`is_forall`, `get_token_set`, ...), and `expr_str`, only for messages.
- *The reading of sorts.* The declarations (`sort`, `real x`, `default`), the sorts that inference
  gives when a line is read and the sort of a binder (`binder_node_sorts`) are what a formula
  *means*, like the parse. The kernel reads them (`k_binder_sorts`, `pos_sort`, `variable_sorts`)
  but doesn't compute them again. What makes this safe is that the reading is stable (§8.4).

Everything of the search is not trusted: its unification, its alpha-equivalence, its substitution
and its reading of the condition of a binder. The kernel has its own (`k_equal`, `k_replace`,
`k_bound`).
`tests/test_kernel_boundary.py` checks which functions of the module the kernel calls: none of the
search. `tests/test_kernel_differential.py` compares the kernel's and the search's equality and
substitution on generated terms. The kernel sees the knowledge base only through `KernelEnv`, a
read-only view, so it can't change anything while it checks.

```
            trusted                         not trusted
   ┌──────────────────────────┐    ┌──────────────────────────────┐
   │ kernel (k_*, kernel_     │    │ search: derive_expr,         │
   │   verify, ..._block)     │    │   impl_elim, unification,    │
   │ parser                   │    │   sub matching, ∀ stripping  │
   │ normal forms (flat, sym, │    │ .kurtc files (hints)         │
   │   calc)                  │    │ the editors, the LSP         │
   │ the theories' axioms     │    │ --latex, --markdown, --lean  │
   │ def (conservative forms) │    │                              │
   └──────────────────────────┘    └──────────────────────────────┘
```

The left column is what a reader has to believe, and it is small and separate from the right
column. The right column can only make Kurt find fewer proofs or slower ones, not accept a wrong
one.

## 8. Why the kernel's checks are sound: the order-sorted semantics

This section argues that a step the kernel accepts is valid: its goal is true in every model of
the facts it uses. It is the argument behind the conditions of `doc/kurt-soundness.md` §10, and it
shows which check each part rests on.

### 8.1 Models

A model `M` has:

- *Objects*: a non-empty set `D` of objects, the sort `any`.
- *Sorts*: for each user sort `S`, a non-empty subset `D_S ⊆ D`, with `D_T ⊆ D_S` for `T ⊂ S`.
- *Constants*: for each constant, an object of the set of its sort.
- *Operators*: for each operator, a total function. Its result lies in the set of its result sort
  *for every argument*. A value outside the intended domain gives some object of the result sort,
  never "undefined". An overloaded operator (8.5) is one such function with several result sorts.
  For its greatest signature this holds for every argument, and for a smaller one when the
  arguments lie in that sort.
- *Relations*: `prop` operators are relations, `=` is identity, and the operations of the
  calculator are the real ones on `D_num ⊇ ℝ`.
- *Descriptions*: a description (`builtin the description`, the `the` of logic.kurt) is, for each
  sort `S`, a choice function `ε_S` on the subsets of `D_S`. It gives `ε_S(A) ∈ A` for a non-empty
  `A`, and some object of `D_S` for the empty one, since `D_S` is non-empty. Then `the x:S φ`
  denotes `ε_S({d ∈ D_S | φ(d)})`. Where exactly one object of `D_S` satisfies `φ`, that is it, so
  the polymorphic rule "the" holds for every sort.

An assignment `ρ` maps each variable of sort `S` to an object of `D_S`, and a variable without a
sort to one of `D`. A formula is true in `M` iff it is true under every assignment. `∀ x:S φ` is
true iff `φ` is true for every object of `D_S`, and `∃ x:S φ` iff for one. A fact (`use`, a
proved line) with schematic variables is true iff every instance is. A polymorphic rule (`$$x`)
is true iff, for every sort `σ`, its instance with all `$$` binders over `D_σ` is true.

Two lemmas carry most of the weight:

- *Sorts of values.* If `k_has_sort(t, S)` holds, `t` denotes an object of `D_S` under every
  assignment.
  - A variable or constant of sort `T ⊆ S` denotes an object of `D_T ⊆ D_S`.
  - An application denotes an object of its result sort, by the totality above. That is why the
    kernel needn't check the arguments. For an overloaded operator, the result sort is the least
    sort of the application (8.5).
  - A number denotes an object of `D_num`.
  - A description `the x:S φ` denotes an object of `D_S`. The function `k_value_sorts` gives it the
    sort of its variable (`k_binder_sorts`).
  - An application `f a` of an object `f`, which is no operator and no function symbol
    (`k_is_object_application`), has no sort, so only `S = any` holds. Its value is `f` applied as
    a mapping, fixed by `f` and `a`, and neither the sort of `f` (a set of pairs) nor a place says
    what it is. Giving it the sort of its place would be unsound. In the ZF model,
    `f = {(1, {∅})}` makes `f(1) = {∅}`, and "add-zero" for a real `f(1)` would give
    `f(1) + 0 = f(1)`, which is false there. With `S f(_)` declared (`value_sorts`), `f a` has the
    sort `S`. A constant `f` is then chosen among the objects `d` with `app(d, a) ∈ D_S` for every
    `a`. That there is one is an assumption about the model, so `--strict` refuses the declaration,
    as it refuses `flat`. In the ZF model of the Lean export every object is a set, so `set f(_)`
    holds for every object there. The declaration is made before anything is said about `f`, like
    the sort of a constant. A variable `f` ranges over these objects, and the kernel instantiates it
    only with a symbol whose values have `S` or a subsort (`k_has_value_sort`). A bound variable has
    no such sort, and a symbol defined by a `def` (`is_defined`) has the sort of its definition.
  - Without a sort, only `S = any` holds.
- *Substitution.* `φ[x := t]` under `ρ` is `φ` under `ρ[x ↦ value of t]`, provided that the value
  is in `D_sort(x)`, which `k_has_sort` checks, and that the substitution doesn't capture
  (`k_replace` renames).

With these two lemmas, each check of the kernel can be read as a step in the model, which the next
subsection does.

### 8.2 Each check, and why it suffices

- *The instance of a fact (§3.1).* Each value fits the sort of its variable (step 3, and
  `k_instance` for a bound variable renamed to another one). By the two lemmas, the instance is
  true wherever the fact is.
- *A rule with a premise (§3.2).* Each part of the premise is an instance of a fact, so it is true.
  By modus ponens in the model, so is the instance of the conclusion.
- *A `∀` premise (§3.4).* The new name `y` is in no fact that the premise comes from, gets no value,
  and no other value depends on it. So the facts prove the body for an arbitrary object of the sort
  of `y`, which is the `∀`.
  - Here the sort matters. The `∀` must range over the sort of `y` and no bigger one. The new
    variable of a stripped binder has the sort of the binder, and a polymorphic one the sort of the
    use (8.3).
- *`let z` (§5).* The name `z` is new in the block, and the binder of the result has the sort of
  `z` (`block_result_sorts`, which the kernel compares, `sorts_kept`). Without a sort this is `any`,
  and no fact about a smaller sort applies to `z` inside the block (`k_has_sort`). The lines of the
  block hold for every object of that sort, so the `∀` does.
- *`pick w` (§5).* The witness is new and has the sort of the variable of the `∃`, so the
  existential fact provides an object for it. The result doesn't mention `w`.
- *`assume` (§5).* This is the deduction theorem. The lines of the block hold under the assumption,
  and its fixed variables are arbitrary objects of their sort, like the constants of `let`.
- *Binders compared (`k_equal`, `k_binder_sorts`).* Two binders are the same only over the same
  sort, so the `∀ x:S` of the conclusion is the `∀ x:S` of the goal, not one over a bigger or
  smaller sort.
- *Normal forms.* A `flat` operator is associative and a `sym` one commutative. The theory declares
  this, which is an axiom like a `use`, and `calc` computes on `D_num`.

So a step that the kernel accepts has a goal that is true in every model of the facts it uses. The
conditions on sorts in these checks are what make this hold for an order-sorted model, and the next
subsections give the ones that need more than one step.

### 8.3 Polymorphic rules: one sort per use

A `$$` rule is valid only as a schema: one instance per sort `σ`, all of its `$$` binders over
`D_σ`. The kernel accepts its use only if every `$$` binder of the step is matched with a variable
of one sort `σ` (`k_poly_sorts`). The instance then is the `σ`-instance, which is true. Two sorts
would make another formula, not an instance: `∃! x` over `any` from uniqueness among the numbers.

That each `$$` rule holds for every sort is the claim of the author of the theory:

- *Lean*: for logic.kurt, Lean proves each rule for an arbitrary type, which covers every `D_σ`.
- *The restriction of the mark*: `k_parametric_binders` allows `$$x` only in its binder, in `sub`
  and in `=`, and this guards the claim. In such a rule, the sort enters only through the range of
  the binders and through `sub`, whose values are checked. A rule whose body depends on the sort,
  such as the `$$c ∈ $a` of extensionality, false over the numbers alone, is refused.

So a polymorphic rule is used only where its instance for one sort is a formula that holds, and the
argument of 8.2 applies to that instance.

### 8.4 Why reading the sorts is safe: stability

The kernel reads the sorts of a formula and doesn't compute them. This is sound if a formula means
the same each time it is read (soundness §8.43, §8.45):

- *A stored fact keeps the sorts of its binders.* They are recorded with its renamed variables when
  it is stored (`internal_variable_sorts`). A renamed binder without a recorded sort is read like
  the written one (`k_binder_sorts`).
- *The place of an operator gets no sort after its first use.* Inference gives a place a sort only
  at its first use, and a declaration of a sort after a symbol occurs in a fact is refused
  (`add_sort_signature`, `occurs_in_theory`). So a stored formula over it reads the same later
  (`proofs/soundness/stable-reading.kurt`). The one exception is an overload above all the
  signatures that the symbol has (`complex +` after `real +`), and the terms of the stored facts
  keep their least sorts (8.5).
- *The sort of a constant is final after its first sorted use.* Before it, the constant is any
  object. The first sorted use gives it its sort, and no later line changes it
  (doc/kurt-soundness.md §8.46). A step accepted before, for every object, holds for the objects of
  that sort too. A sort `term` for the constants without a sort, disjoint from the others, would
  break this (soundness §8.45).
- *"No sort" has one meaning, `any`*, for a binder, a variable, a constant of a block and a
  constant (§8.43, §8.45).

So the sorts that the kernel reads are the sorts that the formula had when it was checked, and the
argument of 8.2 holds for every later use of the formula.

### 8.5 Overloaded operators: the least sort

An operator may have several signatures, such as `real _+_ 0 1 2` and `complex _+_ 0 1 2` with
`real ⊂ complex`. In the model it is still *one* total function `f` on `D`. A signature `s` is the
claim that `f` maps arguments of `D_s`, at the places of the signature, into `D_s`. So `D_real` is
closed under `+` in a model of `complex.kurt`. A model that violates a claim is not a model of the
theory, as with a `use`.

These are checked when a signature is added (`add_sort_signature`, `overload_problem`, and across a
`load` `validate_against_loader`, on the union of both sides):

- *One chain, the same places.* The signatures of a symbol on overlapping places have the same
  places and sorts that fit each other (`s ⊆ s'` or `s' ⊆ s`). A signature has one sort at all its
  places, so the signatures of an operator are totally ordered by `⊂`.
- *Only a theory of Kurt adds one to a symbol it didn't declare* (`check_not_frozen`).
- *After the symbol occurs in a fact, only above all the signatures it has.*

The sort of an application `f(t_1 … t_n)` is the *least sort*, computed from the syntax. It is the
smallest signature `s` such that each `t_i` at a sorted place has a sort that fits `s`
(`overload_result_sort`, in the kernel `k_overload_result`). If none fits, it is the greatest
signature. The argument of 8.1 and 8.4 carries over:

- *Regularity* (a least sort exists): the applicable signatures are an up-set of a chain, so they
  have a minimum.
- *Monotonicity* (smaller arguments, no larger result): the signatures are monotone by their
  definition, since `s` is both the domain and the result of its places.
- *The sort of a value (8.1).* If every argument lies in the carrier of its sort, and `s` is the
  least sort, every argument lies in `D_s`, since it fits `s`. So `f` gives an object of `D_s`,
  which is the claim of the signature. For the greatest signature, without information about the
  arguments (the fallback), the result is in its carrier for every argument by the totality above,
  so the claim is true and weaker.
- *Substitution* (8.1) stays valid. A variable of sort `T` takes values that fit `T`. Replacing a
  subterm by one of a smaller sort makes the least sort of the application the same or smaller, so a
  position that fitted the old term fits the new. A fact with schematic variables of a sort `real`
  gets no instance with a complex value. The check of the kernel that each value fits the sort of
  its variable (3.1) compares the least sort of the value, which for `z + 1` is `complex` and
  doesn't fit (`proofs/soundness/overload-complex.kurt`).
- *Stability* (8.4): adding a signature above all the old ones doesn't change the least sort of a
  term that was well-sorted before, since its arguments already fit the old signature, which is the
  smaller. So a stored fact is read as it was. A signature below an old one is added only before
  the symbol occurs in a fact.

The kernel reads the signatures with `pos_sorts`, the sorts at a place, and computes the least sort
of an application again. The search computes it with its own copy of the rule, and a disagreement
is a kernel error.

### 8.6 What this argument assumes

- *The models exist.* Each sort is non-empty, the declared `flat` and `sym` hold, the axioms of
  the theories hold, and the operators can be extended totally into their result sorts. The theories
  of Kurt have such a model, the `ZFSet` of the Lean export, with the reals embedded.
- *Each polymorphic rule holds for every sort* (8.3). Lean checks this for logic.kurt.
- *The parser and the normal forms* (§7).

These are the same things that §7 lists as trusted, read as conditions on models. A step that the
kernel accepts is valid in every model that meets them.

## 9. How the kernel itself is tested

The kernel is tested in four ways:

- *Every step*: every step of every proof file, theory, lesson and exercise in the test suite goes
  through the kernel, and a rejection anywhere fails the tests.
- *Broken certificates*: `tests/test_kernel.py` takes real certificates and breaks them. It removes
  the facts, changes the goal, uses a rule not in the theory, gives a value to a variable of the goal
  or one that depends on a new variable, or makes a capture. For blocks it changes the result, drops
  the `∀`, cites a line that is not the last one or lets a witness leave the block. The kernel must
  reject each one.
- *Attempts that must fail*: `proofs/soundness/` holds proof attempts that must fail. Most of them
  are old bugs of the search, which the kernel would now catch even if they came back.
- *Lean*: `kurt --lean` (a prototype) translates the certificates to Lean 4, so that the kernel of
  Lean can check a proof a third time.

The kernel and the search have disagreed twice so far. Both times the kernel was too strict, with
`=` and `iff` in either order and with a fact covering several flat conjuncts, and the search had
found real proofs.
