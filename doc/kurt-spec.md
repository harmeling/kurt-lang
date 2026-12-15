# The logic of Kurt: a specification

This document says what the logic of Kurt *is*: which terms there are, which symbols are variables,
when a line follows from the facts before it, what a block proves, what a file exports and who may
postulate what. It is normative and short. The reference of the language, with its syntax, keywords
and output, is `doc/kurt-ref.md`. The audit of soundness is `doc/kurt-soundness.md`, and the kernel
with examples is `doc/kurt-kernel.md`. Where this document and `src/kurt/kurt.py` disagree, one of
them has a bug. The rules below are the ones that the implementation is held to.

In one sentence, Kurt is *first-order natural deduction with schematic rules and declared
normalization*. Its facts are first-order formulas whose free variables are schematic, so a fact
stands for all its instances. Its rules are such formulas, read as `premise ⇒ conclusion`. Its
blocks are the rules of introduction and elimination of natural deduction. Two terms are the same
when they have the same normal form under the declared associativity, commutativity and arithmetic.

## 1. Terms

### 1.1 Trees

A term is a leaf or a node. A leaf is a symbol, a number (an exact integer or decimal) or a string.
A node is an operator applied to one or more terms, `[op, t1, ..., tn]`. Formulas have no syntax of
their own. A formula is a term whose result is a statement (§2).

### 1.2 Declared syntax

How text is read into trees is declared in Kurt source, not fixed in the implementation. The
declaration `notation SHAPE POWERS` gives a power for each hole at an end: `_+_ 60 60` is infix,
`-_ 72` prefix, `_! 82` postfix, `(_)` brackets and `_:_→_ 25 25` mixfix. Further declarations are
`arity OP N` (the same as `notation OP__`) or `arity OP SHAPE`, `binder OP` and `alias NEW OLD`. The
core (`minimal.kurt`) declares `( )` for grouping only, `,` for lists and tuples, the space for
application, and `true`, `implies`, `and` and `sub`. The application `f a b` is one node `(f a b)`,
and with `arity f 2` it takes exactly two arguments. The term `(a, b)` is a tuple, a term of its
own, and `(a, (b, c))`, `((a, b), c)` and `(a, b, c)` are three different terms. A pair of brackets
declared by a file is an operator of its own, and only `( )` disappears. An alias is resolved when
the text is read, so no stored term contains an alias.

### 1.3 Normal form

Every term is stored and compared in its normal form. The arguments of a `flat` operator are
collected into one node, so `a + b + c` is `(+ a b c)`. The arguments of a `sym` operator are sorted
into a canonical order, and `=` and `iff` keep the order in which they were written. With
`calc on`, the literal arithmetic of the symbols bound to the calculator is computed. Two terms are
*the same* when their normal forms are equal up to the names of bound variables (α-equivalence).
The arguments of a `sym` operator, `=` and `iff` included, are compared as a multiset. So `flat` and
`sym` are claims, of associativity and commutativity. They are declared before the operator is used
in any formula, never for a symbol of a trusted theory (§9), not for a binder and not for a variable
operator. A `flat` operator may also be prefix, like `-`. Then `-_` and `_-_` are two heads, and
flattening one leaves the other. Declaring either makes the operator a constant.

### 1.4 `inline`

The declarations `inline L = R` and `inline L iff R` define a notation. Every later occurrence of the
symbol of `L`, applied to arguments for its variables, is *read as* `R`. So the symbol occurs in no
stored term and no stored fact. An `inline` has the conditions of a `def` (§7.2), and in addition `R`
contains no binder. Unlike a `def`, it is not allowed inside a proof block (§6.6).

### 1.5 `sub`

The term `sub $x $a A` is `A` with `$a` put in for `$x`, without capture: a binder in `A` whose
variable occurs free in `$a` is renamed first. A `sub` is written only in `use` and `def`, to state
schemas such as "forall-elim" and "equal-elim". It is never nested, and it is evaluated when its
variables have values. In the variable slot of a binder, `sub $x $v %C` stands for *any* condition
on the bound variable `$v` (§3.6), and such a `%C` is used only as `sub $x ... %C`. Where a step
matches a term against `sub $x $a %A` with `%A` unknown, the hole `$x` ranges over the subterms,
statements and terms, at one, several or all of their occurrences. An operator is not an object
(§3.1), so the hole is never the place of an operator. It is not a function symbol, not an operator
with a statement as its result (`=`, `∧`, a `prop P` of arity 1 or more), not a binder and not a
compound operator. In `c = c` the hole is a `c`, both `c`s or the whole, not the `=`. An operator
variable (§3.1) matches an operator by itself, not as a hole.

## 2. Statements and sorts

### 2.1 Statements and terms

Every expression is a statement, which is what is proved, or a term, which is an object. A symbol
has statement places. These are a list of positions, `0` for its result and `1, 2, ...` for
arguments that are statements (`prop _implies_ 0 1 2`). They are declared with `prop` or inferred
from the first use of a new symbol, and then final. *Every other place is a term place.* A statement
at a term place, or a term at a statement place, is a type error, since a statement is not an
object. A claim, an assumption, an axiom and a `show` are statements. By its name, `%A` is a
statement variable and `$x` a term variable. A statement variable is schematic only, since binders
range over terms. The word `prop` is no sort. It can't be declared with `sort`, has no subsorts and
is below nothing.

### 2.2 Sorts

The declaration `sort s` declares a sort, and `s OP POS...` declares that a result or argument of
`OP` has it. Without positions, `s c` declares an object `c` of sort `s` (place 0). It can't become
an operator afterwards (`arity`, `prefix`, `infix`, `postfix`), and for an operator the place of its
value is written, `s OP 0`. An *application of an object* is `f a` with `f` applied as a mapping,
where `f` is no operator, no function symbol (no `arity`, no sorted argument place), no binder and
no predicate. It has no sort, whatever the sort of `f` and its place. Its value is fixed by `f` and
`a`, so a sort for it would be a claim about `f` (doc/kurt-kernel.md §8.1). The exception is the
sort declared for the values of `f`, `S f(_)`. This is a claim about `f`, made before anything is
said about it, and it assumes that such an `f` exists, so `--strict` refuses it, as it refuses
`flat`. A constant `f` is then one of the objects whose values all lie in `D_S`, and a variable `f`
ranges over them. A bound variable has no such sort. An instance of such a variable is a symbol
whose values have `S` or a subsort. A symbol defined by a `def` has the sort of its definition.

The sort `any` is a core sort of every file and the supersort of every sort. Every value fits where
`any` is required, and a value of sort `any` fits no other sorted position. It can't be declared
again. Every symbol without a sort is over all objects, `any`. This holds for a variable, a bound
variable and a constant of a block, with one reading inside a formula as at its top, and for a
constant until its first sorted use gives it a sort (§2.4). The declaration `any x` declares one
that no use changes. An operator position without a sort takes every value. Every other sort is a
user sort. There is no sort of the symbols without a sort, disjoint from the others, since it would
be unsound with the first sorted use of a constant.

### 2.3 Subsorts

An item of a `sort` line is a name or a chain of names, read like `chain`. So `sort set real int`
declares the new names and `int ⊂ real ⊂ set`. The relation of subsorts is the transitive closure of
the declared pairs and has no cycle. A value *fits* a sort `T` if and only if its sort `S` is `T` or
`S ⊂ T`, or `T` is `any`. A value without a sort fits only where `any` or no sort is required. The
sort of a value is the sort of its symbol (declared, inferred or of its variable), the one sort of
all number literals, the result sort of the operator of an application, or the sort of the body of
a `sub`. A position of sort `T` takes only a value that fits `T`, and a type error otherwise. A
variable of sort `T` takes only such a value. A binder over `T` binds a variable of sort `T`, and two
binders are the same only over the same sort. A binder over the elements of a set written by its
elements (`∀ x ∈ {1, 2}`) counts as one over their sort, and no other set has a sort for its
elements.

A rule whose bound variable the author wrote `$$x` is polymorphic, with a sort variable of the rule
and one sort per use. It is used for a binder of any smaller sort, and each `sub` then checks that
what it puts in has the sort of the variable. A `$$x` occurs only where it is bound, in `sub`s and
as a side of `=`. It may not stand in `$$x ∈ $a`, since there the elements of the sort matter. It is
bound inside the rule, not by an outer `∀`, and it has no sort of its own. All sorts are inhabited.
A *description*, the `the x P(x)` of logic.kurt and the binder with the role `description`, has the
sort of its bound variable, not a sort of the symbol. It denotes an object of that sort: one with
P(x) where exactly one has it, else some object of the sort, which exists since every sort is
inhabited (doc/kurt-kernel.md §8.1).

### 2.3a Overloading

An operator may have several signatures on the same places when their sorts are in one chain
(`real _+_ 0 1 2`, `complex _+_ 0 1 2`, `real ⊂ complex`). A theory of Kurt adds one to a symbol of
another file, and after the symbol occurs in a fact, only a signature above all that it has. The sort
of an application is its *least sort*, the smallest signature whose sort every argument at a sorted
place fits, or the greatest if none does, from the syntax alone. A place takes every value that fits
the greatest signature. A new constant at a place gets the smallest, so a file reads as before the
overload. A signature is a claim about the model, that the carrier of its sort is closed under the
operator, not a fact (doc/kurt-kernel.md §8.5). Unrelated sorts, ad hoc overloading, are not part of
it.

A *widening* is a second signature at some argument places only, not at the result, of a sort above
the one they have (`real converges 1 2 3`, then `ereal converges 2`, in sequences.kurt). The
operator has the larger sort at those places, and nothing else changes. The result keeps its sort,
so every term keeps its least sort. As for an overload, a new constant there, and a `$` variable with
no other sorted place, gets the smaller sort.

### 2.4 Inference: the first sorted use is final

A symbol without a declared sort gets one when a line is read. A constant gets the sort of its first
sorted use. This includes a constant that a file loaded without a sort, and the number literals. The
sort is the greatest one that fits all of its places in that line, their meet (§2.3). Where that use
also takes smaller sorts and is an element (the left of `∈`, an element of `{a, b}`), the sort is the
`default` of the file if it fits, and otherwise the sort of the position. Before that, at places
without a sort (`=`, the element of `∈`), the constant has none and is any object. The sort it gets
is final. A later use that doesn't fit, also at a smaller sort, is a type error that names both
places. To use the constant at a smaller sort, a file declares that sort before its first use.

Some sorts are not inferred: a declared sort, the sort of a symbol of a loaded file (it is the sort
of that file), a defined symbol (the sort of its right side), a witness (the sort of the variable of
the existential) and a `$$x`. A fact (`x ∈ Nat`) gives no sort, and `=` gives no sort. The place of
an operator gets a sort only from a declaration before its first use, or from the `default`. A
variable (`$x`, `var`, a bound variable) gets its sort per formula, from all its places in it. It is
the smallest sort required, and at an element the `default` decides. Without places it is the
`default`, and without that `any`. So a formula reads the same wherever it is read. An inner `∀ y`
and the same `∀ y` as a line of its own, whose variable becomes schematic, are over the same objects.
A constant of a block (`let`, a fixed variable of `assume`) gets its sort like any constant, and it
is a variable of that sort in the result of the block (§6).

### 2.5 `default`

The line `default s` stands after `sort s`, not for `prop`, at the top of a file. From that line on,
every `$` variable, operator position, bound variable and new constant of the file without a declared
or inferred sort gets `s`. An operator position gets it at the first use of the operator, except a
statement place, and the variable slot of a binder gets it too. A new constant gets it at its first
appearance, like a declaration. The line `default any` is the same as no default, since a symbol
without a sort is any object anyway, and a constant then gets its sort at its first sorted use. A
file has at most one `default` at the top level, and once more inside a `sandbox` or `expect`. The
`default` does not cross `load` (§8.2), but the sorts it gave do.

## 3. Symbols: schematic, fixed, bound

Every occurrence of a symbol in a formula is one of three things: a *schematic variable*, a
*constant* or a *bound variable*. The kind decides what an instance of the formula is.

### 3.1 Schematic variables

A symbol beginning with `$` (a term) or `%` (a formula) is a variable by its name. A plain name
declared `var x` is a variable too, a term or a formula by its first use. The free variables of a
fact are schematic, so the fact holds for every instance. A `$` variable and a `var` used as a term
take a term, a `%` variable and a `var` used as a formula take a formula, and a sorted variable takes
a term of its sort. A variable operator (`var ∘` with `notation _∘_ 70 70`) takes an operator.

A bare operator (`=`, `∧`, a `prop P` with `arity P 2`) is no formula, although its signature gives
a statement as its result, since that is the result of its application. So a `%` variable never
takes one. An operator is not an object, so a bare operator with a term as its result is no term
either. A `$` variable doesn't take it, and in a formula it is a type error. The exception is the
argument of an operator parameter, the place of an operator variable in the left side of a
definition. An example is `_+_` in `group(R, _+_, 0, -_)`, by `def group($G, _∘_, $e, ι_) ⇔ ...`
of group.kurt, and a function symbol is written with its holes there too, `ι_`. There it must fit
the signature that the declarations of the operator variable fix: its number of arguments, whatever
the shape (prefix, postfix, infix, mixfix or a function symbol), and its statement places, not its
shape, binding powers or sorts. A function that is a value is a mapping (set.kurt). Each use of a
fact gives its variables new names, so a variable name is never shared between a fact and a goal.
Where a statement is required, as an argument of a connective, the body of a quantifier or a line, a
bare operator is a type error, also one with a statement as its result (`¬ P` with `arity P 2`,
`A ∧ (=)`, `P ⇔ Q`). This holds also inside an operator that is itself an expression
(`(¬ (=)) a b`).

### 3.2 Outer universal quantifiers

When a formula is stored or claimed, its outer `∀`s *without a condition* are removed, and their
variables become schematic. A `%` name stays a statement variable. So `use ∀ x (P x ⇒ Q x)` and
`use P $x ⇒ Q $x` are the same fact, and a claim `∀ x P x` is first derived as `P x'` for a new
`x'`, then as the whole formula. A `∀` with a condition is not removed, and rules give its meaning
(§3.6).

### 3.3 Constants

A symbol that is not a variable is a constant. It is declared by `const c`, introduced by `def`,
`let`, `pick`, `brackets`, `binder`, `flat`, `sym`, `chain` or a binding to the calculator, or used
for the first time in a formula without a declaration. The last case is reported as
`const c ; added constant`, and it is an error with `--strict`. On a level, a symbol is a constant
or a variable, never both, and the role does not change once it is set. The constants of a block
are forgotten when the block closes. Numbers are constants.

### 3.4 Fixed variables

Inside an `assume A` or `case A` block the free variables of `A` are *fixed*. They are not renamed,
not instantiated and not bound by `let`. In `assume P $x`, `$x` is one arbitrary object for the
whole block, so `P $x` follows and `P $y` does not. Closing the block gives `P $x ⇒ ...`, a schema
again. The free variables of a condition of `let` other than the name of the `let` are fixed in the
same way. The line `let x`, for a new name or a declared `var x`, makes the name a *constant* of its
block. The line `let $x` is refused, since a `$` name is always a variable. A `$` or `%` name made a
constant by a block around it stays a constant in nested blocks.

### 3.5 Bound variables and scope

A `binder` has a variable slot, its first argument, and binds that variable in its *condition* and
in its *body*, the last argument. Arguments in between are outside the scope, such as the range
`(a, b)` of `sum i (a, b) T` and the point `a` of `lim v a T`. In `sum x (0, x) x`, the `x` of the
range is the outer `x`. Bound variables are renamed freely (α-equivalence). A constant, a schematic
variable or an operator is never renamed. A set builder `{x ∈ A | P}` is a binder written infix
(`|`).

### 3.6 Conditions

The variable slot may hold a condition, as in `∀ x > 0 P(x)` and `∃ d ∈ A (...)`. The variable bound
by a condition is the first symbol of the condition, as written, that is new or a variable and not
bound by a binder around it. It is decided when the line is read and stored with the condition, so
the binder binds the same variable for the rest of the file, whatever is a constant later. A
condition without such a symbol is an error. A condition is part of the formula, and
`∀ x > 0 P(x)` is not `∀ x (x > 0 ⇒ P(x))`. Rules say what a condition means, in logic.kurt
"forall-cond-elim", "exists-cond-intro", "forall-cond-def" and "exists-cond-def". A binder with a
condition matches the binder `sub $x $v %C` of a rule, with `%C` the condition in which every
occurrence of the bound variable is the hole `$x`. It never matches a binder without a condition, and
a binder without one never matches `sub $x $v %C`.

### 3.7 Instances and bound variables (capture)

A value of a schematic variable must not contain a variable that is bound at the place where the
schematic variable occurs, with two exceptions:

- *A `%` variable* `%A` may contain the bound variable `$x` if every occurrence of `%A` in the rule
  is inside a binder over `$x` or inside `sub $x ... %A`. This is what `(∀ $x %A) ⇒ sub $x $a %A` is
  about. In `sep(%F) ⇔ ∀ A ∃ B ∀ y (... sub $p y %F)` the value of `%F` can't contain `B`, since the
  first `%F` is outside the `∃ B`. A variable that only `sub`s bind, the `$p` here, may always be
  contained.
- *A `$` variable* `$T` of a *postulated* formula (`use`, `def`, `todo`, but not a variable of an
  outer `∀` that the formula writes out) may contain the bound variable `$i` if `$T` occurs as the
  whole body of a binder over `$i`, and otherwise only inside binders over `$i` or inside
  `sub $i ... $T`. Such a rule uses `$T` only for the bound variable or with something put in for
  it, so `$T` stands for a term that depends on `$i` (`(sum $i ($a, $a) $T) = sub $i $a $T`).

Anywhere else, a `$` variable in the scope of a binder is one fixed term. In
`(∀ $x ($x = $T)) ⇒ Q`, `$T` does not depend on `$x`. A derived fact has no dependent variables,
whatever its form, and its variables stand for terms. There is no declaration of dependence and no
condition of distinct variables. The form of the rule decides, and the kernel checks it (§10).

## 4. Facts, levels, and the theory

### 4.1 Levels

A file is checked one level deep, in a sandbox of its own. Every `proof`, `assume`, `case`, `let`,
`pick`, `sandbox` and `expect` opens a level, which a dedent closes, or `qed`, `break` or the end of
the file. The *theory* at a point is the list of facts of the current level and of all levels around
it. A fact of a level and its declarations (`const`, `var`, syntax) disappear when the level closes.
Only the formula that the closing gives (§6) remains, on the level above.

### 4.2 Kinds of facts

How a formula entered the theory is its status, and a label never changes it:

| source | status |
|---|---|
| `use F "label"` | axiom: accepted without proof |
| `def c(...) = R`, `def p(...) iff R` | definition: conservative by its form (§7.2) |
| `inline` | notation: in no fact at all |
| `todo F`, a step admitted by `todo` | admitted: the file is "almost checked", never "checked" |
| `assume A`, `case A`, the condition of `let`, the fact of `pick` | hypothesis of its block |
| a line, a `show` whose `proof` closes, the result of a block | derived |
| the rules of `chain`, the rules for `{a, b, c}` | generated axioms (§7.4, §7.5) |

The status decides what a result rests on. A derived fact rests on the axioms, definitions,
admitted facts and generated axioms that its proof uses, and a hypothesis is discharged when its
block closes (§6).

### 4.3 Labels and `local`

A line `F "label"` names a fact, and `F local "label"` names it and keeps it in its file. A fact is
*exported* by `load` if and only if it has a label and is not `local`.

## 5. The step relation

A line `G` is accepted if and only if one of the following holds for the theory at that point. The
line is a claim without a keyword, the final goal of a `show` or each conjunct of a conjunction. The
order below only decides which reason Kurt prints. In all cases the free variables of `G` are
schematic and *blocked*. They get no value, so `P $x` claims `P` of everything, and a derived `G` is
a fact for all values of its variables.

### 5.1 Truth

`G` is `true`.

### 5.2 Instance

`G` is an instance of a fact `F`. There are values for the variables of `F` (§3.1, §3.7) such that
`F` with the values is the same term as `G` (§1.3).

### 5.3 Rule (modus ponens)

There is a fact `P ⇒ C`, or a fact `L iff R` with the role `equivalence`, read as `L ⇒ R` and as
`R ⇒ L`. There are values for its variables such that `C` is `G` and the instance of `P` is
*covered*. Each conjunct of `P`, flattened, is covered in one of four ways:

- *By a fact*: the conjunct is an instance of a fact.
- *By a conjunction*: a group of conjuncts is an instance of one fact that is a conjunction.
- *By an eigenvariable*: the conjunct is `∀ y B`, and `B` is an instance of a fact with a new
  eigenvariable for `y`. The eigenvariable gets no value, no `$` variable of the rule depends on it,
  and it occurs neither in `G` nor in a cited fact.
- *By computing*: with `calc on`, and with every variable of `P` given its value by `C` = `G` alone,
  the conjunct holds when computed (§5.6). An example is the `1 > 0` of `$m > 0` with `$m := 1`, and
  nothing is guessed.

Values are filled in as they are, with the rule of capture of §3.7, and `sub` is then evaluated. One
rule is one step, so `C` from `A`, `A ⇒ B` and `B ⇒ C` takes two lines.

### 5.4 Conjunction

`G` is `A ∧ B ∧ ...`, and each conjunct is accepted on its own ("and-intro").

### 5.5 Case elimination

`G` is the goal of `case` blocks (§6.1). The theory holds the general binary rule
`(%A ∨ %B) ∧ (%A ⇒ %C) ∧ (%B ⇒ %C) ⇒ %C` ("or-elim", with the role `disjunction`), a fact
`A1 ∨ ... ∨ An` and, for every `Ai`, a fact `Ai ⇒ G`.

### 5.6 Calculation

`calc on` is in force, and `G` follows by computing. The line `calc on` holds from its line, at the
top level of the file, to the end of the file. It is a declaration of the file like `load`, said
once, not exported and without a `calc off`, and it acts as a `use` of the true equations and
comparisons of numerals. `G` is a comparison of numbers by a relation bound to the calculator that
holds when computed (`3 <= 4`, `¬(2 = 3)`, `3 ∈ Nat`), or a fact computes to the same normal form as
`G` (`x = 5` from `x = 2 + 3`). The calculator computes exactly, with integers, decimals, fractions
and the matrices of matrix.kurt, and it computes nothing that has no exact value. A line is stored as
written. With `calc on` it is first searched in computed form against computed facts, then as
written.

### 5.7 Rewriting

Rewriting is a special case of 5.3, with a rule of the form `... (sub $x $a %A) ... ⇒ sub $x $b %A`
("equal-elim", "iff-subst"), where `G` differs from a fact at some places. Kurt may add derived lines
of its own before `G` (`17a`, `17b`, ...), each accepted by this relation. They are the instance
`s = t` of a rule with conditions whose conditions are facts (conditional rewriting), one rewrite per
place for a line that changes up to four places, and `L = L` ("equal-intro") as the fact before the
first line of a chain. An instance is not printed, and the reason of `G` names its rule, as in
`by equal-elim(K7(12), 16)`, but it is a derived line like the others. A rewrite may replace a group
of arguments of a `flat` operator, any subset if the operator is also `sym`, and otherwise
consecutive ones.

### 5.8 Admission

The line before `G` is a bare `todo`. Then `G` is admitted, its certificate says so, and the file is
not complete.

### 5.9 Restatement

`G` is the same term as the last fact. It is accepted and not added again.

## 6. Blocks: the rules of natural deduction

A block has a *hypothesis* and *constants* of its own, and when it closes, its *result* is made from
its last fact `L`. These conditions hold for every block:

- No individual constant of the block occurs in the result. A symbol of the *vocabulary* may occur,
  one with an arity, a declared operator, a binder or a `prop` symbol, except the witness of a
  `pick`.
- No symbol that a `def` of the block defined occurs in the result, whatever it is (§7.2).
- Every binder of the result binds the same variable outside the block as inside.
- A constant of the block that has a sort (§2.4), such as a `let x` that a line made a number or a
  fixed `$x` of an `assume`, is a variable of that sort in the result.
- The block has at least one fact, and a bare `todo` is not its last line.

The kinds of blocks below say what their hypothesis is and what their result is.

### 6.1 `assume A` / `case A` (⇒-introduction, ¬-introduction)

`A` is a fact of the block, with its free variables fixed (§3.4). The conjuncts of a conjunction `A`
are facts too if a rule gives them ("and-elim"). The result is `A ⇒ L`. If `L` is the falsum (role
`falsum`), the result is also `¬A` (role `negation`). A `case` is an `assume` whose results are
meant for 5.5.

### 6.2 `let x1, ..., xn` / `let C` / `let x with C` (∀-introduction)

Each name is new, no constant and not fixed by a block around it, and it is a constant of the block.
A condition `C` is a fact of the block, with its other free variables fixed. The result is
`∀ xn (... (∀ x1 L))`, in the reverse order of the names, and with a condition it is `∀ C L` binding
`x`. A `%` name gets no quantifier. The block requires the role `universal` (`load logic`).

### 6.3 `pick c with F` / `pick F` (∃-elimination)

The theory has a fact `∃ y B` (role `existential`) with `B[c/y]` the same term as `F`. Or it has
`∃ C B` with a condition, and `F` is the same as `C[c/y] ∧ B[c/y]`. Or such a fact follows in one
step, and Kurt adds it as a line of its own. The witness `c` is new and a constant of the block, and
`F` is a fact of the block. The witness has the sort of `y`, and no other (§2.4). The result is `L`,
in which `c` does not occur.

### 6.4 `show G`, `proof`, `qed` (a lemma)

The line `show G` registers a claim on its level, and `proof` opens a block for the latest claim.
When the block closes, by `qed`, a dedent or the end of the file, `G` is derived by §5 from the
theory at that point, with its free variables blocked. It does not have to be the last line of the
block. The proved `G` is a fact of the level above, with the label of the `show`. A `qed` that isn't
written is a derived line. A claim without a proof at the end of its file is an error. A `break`
right after `show`, or after the `break` of its `proof`, withdraws the claim, which then counts as a
`todo`.

### 6.5 `sandbox`, `expect "KIND" ["TEXT"]`, `break`

A `sandbox` is discarded when it closes, and nothing of it remains. An `expect` block must raise an
error of the named kind, and with the text in its message, somewhere inside, also while a nested
block closes. It is discarded either way, and closing it without the error is itself an error. A
`break` closes the innermost block at once and discards it. It cannot close the level of the file
itself.

### 6.6 What a block may not contain

The keywords `use`, `inline`, `chain` and `load` and the declarations of syntax and sorts
(`notation`, `arity`, `binder`, `flat`, `sym`, `alias`, `sort`, `default`) are not allowed inside
`proof`, `assume`, `case`, `let` or `pick`. A `use` and a `chain` postulate facts, so the result
would look proved although it rests on them. A `load` and the declarations change what the file
contains and how it is read, beyond the block. An `inline` is a notation that is read away while
parsing, and it is refused there too. They are allowed at the top level of a file and anywhere
inside a `sandbox` or `expect`, whose content is discarded. A `def` is allowed in every block
(§7.2), since it postulates nothing and is local to its block.

## 7. Postulates

### 7.1 `use F`

A `use` adds the formula `F`, a statement, as an axiom, schematic in its free variables. Kurt warns,
and does not refuse, when `F` is a bare `%A`, or `%A ⇒ X` or `X iff %A` with `%A` not in `X`, since
these make everything or `X` provable. The keyword `use` is the right one for a recursive,
conditional, implicit or characterizing definition.

### 7.2 `def L = R` and `def L iff R` (conservative definitions)

A `def` is accepted if and only if these conditions hold:

- *The connective*: `=` has the role `equality` and `iff` the role `equivalence`, from equality.kurt
  and propositional.kurt. They are reflexive there, which the argument below needs.
- *The left side*: `L` is one new symbol `c`, or `c` applied, possibly curried, to parameters that
  are distinct variables or tuples of distinct variables. The symbol `c` is new: used in no fact, not
  bound to the calculator, not `flat` or `sym`, not in a `chain`, not a binder and not of the core.
  A declaration `arity`, `prop`, `infix` or of a sort for `c` before the `def` is fine.
- *The right side*: `R` has no free variables other than the parameters and does not contain `c`,
  with aliases already resolved. It is a term for `=` and a formula for `iff`. A constant is no
  variable, so `R` may mention constants. These are the constants of the file and, inside a block,
  those of the block (a `let x`, a witness of `pick`, a variable fixed by an `assume`, §3.4). They
  are fixed objects there, and `R` is a term about them.
- *A batch*: definitions separated by commas are checked from left to right, with the earlier
  entries visible, and the batch adds nothing unless every entry passes.

A `def` inside a block (`proof`, `assume`, `case`, `let`, `pick`) is local to it. The symbol `c` is a
constant of the level of the block, and the defining fact is a fact of that level. Both are gone when
the block closes, since its declarations are discarded with the level (§4.1). The result of the block
(§6) must not mention `c`, whatever `c` is, an operator or a statement too, unlike the symbols of the
vocabulary of §6. After the block, `c` is an unknown symbol again, and a later block may define it
anew. At the top level of a file a `def` is as described above, and `load` exports it if it has a
label (§8).

This is why a `def` is conservative. The symbol `c` has no meaning yet, so any model of the theory
extends to one in which `c(x1, ..., xn)` denotes `R`, and the defining equation holds by reflexivity.
The tuples are free, so two are equal only if their components are ("pair-eq" of set.kurt). So the
theory with the `def` proves nothing in the old vocabulary that it didn't prove before. Inside a
block, the same holds for the theory of the block, whose constants are fixed objects that each model
of the block interprets, so `R` denotes one value there. Nothing derived with `c` leaves the block
except a result without `c`, which is then a consequence of the theory of the block alone. This is
why the result must not mention `c`. The line `let x` with `def k iff P x` as the last line would
give `∀ x (k iff P x)`, in which `k` is no longer a name for one statement, and `P c ⇔ P d` would
follow (doc/kurt-soundness.md §8.51).

A `def` is a fact like a `use` and is used by §5.2, §5.3 and §5.7, and its status stays `def`. Some
definitions are refused, since each would prove something new (`1 = 2`, `false`, ...). These are a
`def` with a variable only on the right (`def c = $y`), a recursion (`def liar iff ¬liar`), an
argument that is not a variable (`def f(a) = a`) and a `def` of an operator that has a meaning.

### 7.3 `todo` and `todo F`

The line `todo F` adds `F` as an admitted fact, which is postulated (§3.7), and a bare `todo` admits
the next line (§5.8). Both make the file incomplete.

### 7.4 `chain R0 R1 ... Rk` (k ≤ 2)

Each `Ri` is a constant, non-binding infix relation with a statement as its result, and `chain` adds
`const` and `prop Ri 0`. For every ordered pair (i, j), the declaration adds the axiom
`($a Ri $b) ∧ ($b Rj $c) ⇒ ($a Rmax(i,j) $c)`, named "chain-trans-Ri/Rj" after the two relations, and
with `%` variables if the relations take formulas. The later relation absorbs the earlier, so
`chain = <` is a different claim than `chain < =`. All chains together form a graph without cycles.

A `chain` also enables a notation. A continuation line `  R t`, indented under a line `s R' u`, is the
line `s R'' t`, with `R''` the relation of the largest index seen so far in the chain, and §5 checks
it like any line. The same holds when the line `s` above is a term and not a statement. Then `s` and,
indented, `R t` are the line `s R t`, and a term line that no such line follows is the error "must be
a statement" at its line. Independent of `chain`, `a R b S c` on one line is `(a R b) ∧ (b S c)`, for
relations with a statement as their result, terms as arguments and the same binding power.

### 7.5 Generated rules for sets by their elements

With the roles of set.kurt, each `{a1, ..., an}` in a line adds axioms to the level of the file. They
are "element-i-of-n" (`$yi ∈ {$y1, ..., $yn}`) and "enumeration-n"
(`$x ∈ {$y1, ..., $yn} iff $x = $y1 ∨ ... ∨ $x = $yn`), and for a set of constants of the file the
"enumeration" of that set. They come from a trusted source, are `local`, and are checked by the
kernel like any rule.

### 7.6 `builtin OP role`

The declaration `builtin` binds a symbol to an operation of the calculator (`add`, `lt`, `naturals`,
`element`, `matrixbrackets`, ...), which is an infinite family of axioms (`1 + 1 = 2`, ...). Or it
gives the symbol a role in the search (`equivalence`, `disjunction`, `negation`, `falsum`,
`equality`, `universal`, `existential`, `setbrackets`, `setbuilder`, `emptyset`). This is the only
way in which a symbol gets a meaning from Kurt itself, and no symbol has one by its name. A role has
one symbol and needs the matching `prop` signature, and only trusted files assign roles (§9).

### 7.7 `flat`, `sym`

The declarations `flat` and `sym` are claims of associativity and commutativity. They are built into
the normal form (§1.3), so they act on every term in which the operator occurs.

## 8. Files

### 8.1 Each file on its own

A loaded file is checked in a new context, the core plus what it loads itself, and nothing of the
file that loads it. Its exports are then added to the loading file. So the order of two `load`s
changes nothing that either proves, and a proof in a library depends only on the axioms and loads of
the library. A file that is already loading, in a cycle, is an error, and a file that has finished
loading is loaded once.

### 8.2 What crosses the boundary (the export bundle)

From a file, `load` brings:

- *Facts*: its exported facts (§4.3), with their internal variable names, sorts and dependent
  variables.
- *Symbols*: the symbols these facts need, the symbols bound to the calculator or to a role,
  `inline`, `tex` and `lean` symbols, and the symbols that the file declares at its top level without
  `local`. Each comes with everything known about it: fixity, arity and shape, `prop`, sorts,
  `binder`, `flat`, `sym`, `alias`, `tex`, `lean`, the file that declared it and the marker of being
  frozen. Brackets declared by the file and aliases of exported symbols come too.
- *Sorts and the rest*: its sorts, its subsorts, the sort of all objects and the sorts of the
  elements of its sets (§2.3), its chains whose relations are all exported and its open `todo`s. Its
  `default` (§2.5) does not cross, nor the sort of the name of a `$` variable, since its facts carry
  the sorts of their variables.

These are not exported: a fact without a label or marked `local`, a declaration inside a block or
with `local`, `var`, the constants that Kurt added at a first use, and `calc on`. A `var n` of a
loaded file never makes the `n` of the loading file a variable, since its schemas arrive with
internal variables. A symbol whose `def` is `local` stays with its definition. An exported fact that
needs it is an error, as is an exported fact that needs a `local` declaration.

### 8.3 Validation against the loader

The bundle is applied only if these conditions hold for every symbol that both sides know:

- Its declarations do not contradict each other, though one side may have more, such as a later
  binding to the calculator.
- It is defined by the same `def` on both sides or by none, since a `def` is conservative only for a
  new symbol.
- It is nowhere a constant on one side and a variable on the other, a sort on one side and a term
  symbol on the other, a statement (`prop`) on one side and a term on the other, or an alias on one
  side and a symbol of its own on the other, unless it is the same alias.
- It is declared (`infix`, `prefix`, `postfix`, `arity`, `brackets`, `binder`, `flat`, `sym`,
  `alias`) by one file only, and an operator by its shape (`_-_`, `-_`, `_:_→_`). Two files may share
  a token in different shapes if the shapes of both together are read in one way.

For the sorts, a sort is declared by one file only, a position of a symbol has one sort on both
sides, and the subsorts of both sides together have no cycle. Both sides name the same sort of all
objects, or one names none, and the elements of a set have one sort. A fact already present, with
the same file, line and label, is added once.

## 9. Trust: who may postulate

### 9.1 Trusted sources

The trusted sources are the core `minimal.kurt`, read at the start and never loaded, and the theories
that come with Kurt (`src/kurt/theories/`), found by name and never shadowed by a file of the same
name elsewhere. They are also the files in a directory given with `-p DIR` (or the `theoryPaths` of
the editor), and the sources that Kurt generates (the transitivity of chains, sets by their
elements). Everything else is untrusted: the checked file, a file found next to it or in the working
directory, a `load` with a path (`load ./propositional`), text from the shell, an unsaved buffer of an
editor and Python.

### 9.2 Frozen symbols

The symbols declared by a trusted file are frozen. An untrusted file may not declare them anew
(`infix`, `prop`, ...), make them `flat` or `sym`, or put them into a `chain` that derives anything
new about them. Frozen relations may come first in a chain, in an order in which their own theory
chains them. An untrusted file may not assign a role (§7.6), and `def` defines only with the `=` and
`iff` of the trusted theories. An alias in the loading file for a symbol of a loaded file, or the
other way round, is refused.

### 9.3 `--strict` (grading)

With `--strict`, an untrusted file may not contain `use`, `todo`, `flat`, `sym`, `builtin` or `save`.
Its `chain` generates nothing, so each rule of §7.4 must be a fact before the line or follow in one
step. Every symbol must be declared before its first use. These stay allowed: declarations of syntax
and sorts, `def` and `inline`, which are safe by their form, `calc on`, proofs, and anything inside a
`sandbox` or `expect`, which is discarded. Trust comes from where a file is read, never from its name
or content, and the axioms of the trusted theories are trusted by definition.

### 9.4 The only source of truth

Everything that Kurt writes (`.kurtc` certificates, `save`, documents) is either Kurt source that is
checked again or hints that the kernel checks again. It is never a copy of facts that is believed.

## 10. The kernel

### 10.1 Every step has a certificate

For each line it accepts, the search produces a certificate. It records the kind of step, the goal,
the rule, how the rule is read (`fact` or `impl`, one direction of an `iff`), the values of the
variables of the rule, the facts covering the premise, the new names of the stripped `∀`s, or the
block it closes. The kernel (`kernel_verify`, `kernel_verify_block`) checks it without search. A step
that the kernel rejects does not count. A `KernelError` stops the file, and no `expect` catches it.

### 10.2 What the kernel checks

For a `rule` step, the kernel checks the following:

- The rule and each fact are in the theory.
- Only variables get values, and none of the variables of the goal.
- Each value has the kind of its variable, a term or a formula (§3.1), and fits its sort (§2.3, with
  the kernel's own reading of the subsorts).
- A bound variable of the rule with a variable of another sort as its value is one that occurs only
  where it is bound and in `sub`s, and the new sort is smaller. Each `sub` puts in a value of the
  sort of its variable.
- The `∀`s are stripped with the recorded new names. These names are new (names that only the search
  makes, each once, in neither the goal nor a fact, and not fixed by a block), they get no value, and
  the value of no `$` variable depends on them.
- The values are filled in without renaming, and a value contains a bound variable only where §3.7
  allows it. Then `sub` is evaluated with the kernel's own substitution, and a computed condition
  must not contain its own bound variable.
- The instance of the conclusion is the goal, and the instance of the premise is covered by the
  facts as in §5.3.

For `top`, the goal is `true`. For `calc` and `calc-fact`, the comparison holds, or the fact computes
to the goal. For `case-elim`, the rule is the general binary or-elimination, the first fact is a
disjunction, and there is exactly one implication per alternative, in order, each to the goal. For
`todo`, nothing is checked, and the file is incomplete. For a block (`impl-intro`, `not-intro`,
`forall-intro`, `exists-elim`), the kernel checks that the block is of the right kind, that its cited
last line is its last line, and that the result is the one §6 prescribes. Each `let` name and the
witness of `pick` is new in the block, and the picked fact is the body of a known existential with
the witness for its variable. No constant of the block leaves it, and no symbol defined by a `def` of
the block occurs in the result. A constant of the block with a sort is a variable of that sort, or of
a smaller one, in the result, and the witness has at most the sort of the variable of the
existential.

### 10.3 What the kernel trusts

The kernel trusts its own code, the parser, the normal forms (`flat`, `sym`, the calculator), the
axioms of the theories and the roles they assign, the check of conservativity of `def` and plain
helpers. The check of `def` is the form of §7.2, checked when the line is read, and for the kernel a
`def` is a fact of the theory, like a `use`. The kernel uses nothing of the search: not its
unification, α-equivalence, substitution or reading of conditions. It checks the distinction of terms
and formulas of §3.1 again, with its own reading of what a formula is: a statement variable or symbol,
an operator with a statement as its result, or a `sub` whose body is one. The value of a `$` variable
is a term, and the value of a `%` variable a formula.

### 10.4 `.kurtc`

A stored certificate is a hint. It is rebuilt against the facts as they are and checked by the
kernel, and if that fails, the search runs. A `.kurtc` can make a check faster, but it never makes
Kurt accept more.

## 11. Fixed decisions

The following are part of the logic, not gaps to be closed:

- *One rule per line*: no search over several steps, and no `calc` that solves for an unknown or
  combines a rewrite with a computation.
- *Dependence by form*: whether a schematic variable depends on a bound variable is decided by the
  form of the rule alone, with no declaration (§3.7).
- *Recursion by `use`*: a recursive definition is a `use`, not a `def`, since Kurt has no check of
  termination or constructors.
- *Conditions by rules*: a condition of a binder is a part of the formula with rules, not an
  implication built in.
- *Meaning by roles*: no symbol has a meaning by its name, only by a role that a trusted theory
  assigns.
- *Trusted normal forms*: the normal forms are trusted rather than certified.
- *One source*: the `.kurt` file is the only source of truth.

Each of these keeps a line checkable by one rule, or keeps what Kurt trusts small and in the open. A
change to any of them is a change to the logic, and so to this document first.
