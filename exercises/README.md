# Exercises

These are exercises for learning to prove, sorted by topic. Each topic is a folder. Its exercises
are the `.kurt` files in it. Its *scene* is in `theory/`. The scene is a theory that the
exercises load. It declares what the topic talks about, the symbols and how to write them. It also
states the rules that hold there. So an exercise stays small: it only states what is to be proven.

## Working on an exercise

Open the exercise, for example `01-knights-and-knaves/2-two-islanders.kurt`, and read it. Its
comments pose the questions, often in parts (a), (b), and so on. The scene in `theory/` says what
you may use. Each statement to prove is a `show` line followed by a proof that is still a `todo`:

    show (A says knave(A) ∧ knave(B)) ⇒ knave(A) ∧ knight(B)
    proof
        todo
    qed

Replace the `todo` by your proof and check the file:

    cd exercises/01-knights-and-knaves
    kurt 2-two-islanders.kurt

The command `kurt` is there after the installation described in the README. Without it, run
`python -m kurt 2-two-islanders.kurt` in the repository. Kurt checks each line and says why it
follows, or where it gets stuck. As long as `todo`s are left, the output ends with
`Proof almost checked: N todos.` When every part is proven, it ends with `Proof checked`. Don't
change the `show` lines or the scene, and don't add axioms with `use`. Your proof must follow from
the scene. You may add lemmas of your own (`show ... proof ... qed`) before a part that needs them.

The exercises also work in the browser, without installing Kurt. The playground at
[www.kurt-lang.org](https://www.kurt-lang.org) has them in its menu "exercises". A link opens one
directly, for example
[`www.kurt-lang.org/#file=exercises/01-knights-and-knaves/2-two-islanders.kurt`](https://www.kurt-lang.org/#file=exercises/01-knights-and-knaves/2-two-islanders.kurt).
A teacher can hand out such a link. The playground keeps your text in the browser. The menu File
downloads it, for example to hand it in for grading. If you are new to Kurt, start with the
tutorial in `../tutorial/`. It shows how to prove an implication (`assume`), a negation (by
contradiction) and a `∀` (`let`), how to use a `∃` (`pick`) and how to split into cases (`case`).

## Grading

    python3 scripts/grade_exercise.py exercises/01-knights-and-knaves/2-two-islanders.kurt submission.kurt

This command checks the submission as `kurt --strict --all-errors` would. So `use`, `todo` and
`chain` are not allowed and every symbol must be declared. An error doesn't stop the check. The
submission is checked next to a copy of the exercise's `theory/`, which the script trusts, as with
`-p`. Then the script looks up each `show` of the exercise in the submission. It compares the
statements as Kurt reads them, so `A ⇒ B` and `A implies B` are the same statement. The order
doesn't matter. Where the exercise gives a statement a label, the label must match too. For each
statement the script reports one of five results:

- `proved`: a proof that rests on no `todo` and no error,
- `admitted`: a `todo` in its proof, or an error,
- `assumed`: stated with `use`,
- `loaded`: taken from a file, not proved here,
- `missing`: not there, changed, or withdrawn with `break`.

The submission may add lemmas of its own. It may load only what the exercise loads, directly or
through the scene. The script reads this from the `load` lines and doesn't check the exercise. A
loaded file that states an answer is no proof. A report looks like this:

    checked (strict)
    proved: (A says S) ∧ knight(A) ⇒ S
    admitted: (A says S) ∧ knave(A) ⇒ ¬S
    missing: ¬(A says knave(A))
    NOT COMPLETE

The verdict `COMPLETE` (exit code 0) needs a check without errors, every statement proved and
nothing else loaded. The verdict `NOT DECIDED` (exit code 2) means that the only problems are lines
that ran out of their time budget. The option `--budget SECONDS` sets it, 30 seconds by default.
Such a line is not counted against the student. A larger budget decides it. Otherwise the
verdict is `NOT COMPLETE` (exit code 1). Use the teacher's copy of the exercise, not the student's.
From Python, the methods `CheckResult.proves(statement, label)`, `proof_of` and `loaded` answer the
same questions (doc/kurt-ref.md §1).

## Topics

| folder | topic | the scene |
|---|---|---|
| `01-knights-and-knaves/` | propositional logic: puzzles about islanders who always tell the truth or always lie | `theory/island.kurt` |
| `02-family-tree/` | predicate logic: ∀ and ∃ with parents, grandparents, siblings; negating quantifiers | `theory/family.kurt` |
| `03-sets/` | set algebra: subsets, equal sets, the complement and De Morgan | `theory/sets.kurt` |
| `04-functions/` | maps between sets: injective, surjective, composition, image, preimage | `theory/maps.kurt` |
| `05-relations/` | relations: equivalence relations and classes, partial and strict orders | `theory/relations.kurt` |
| `06-groups/` | groups from weak axioms: right inverse and neutral element, uniqueness, equations, subgroups | `theory/groups-scene.kurt` |
| `07-induction/` | induction: Peano arithmetic from scratch; sums and powers | `theory/peano.kurt`, `theory/recursion.kurt` |
| `08-limits/` | limits of sequences with ε and N: first limits, limit laws, uniqueness | `theory/limits.kurt` |
| `09-calculus/` | derivatives and integrals: the rules, ε-δ, the fundamental theorem | `theory/calculus.kurt`, `theory/definitions.kurt` |

Each scene loads what its topic needs from Kurt's standard theories. The first two scenes load only
logic and equality. The scene `peano.kurt` builds the natural numbers from its own axioms. The
scenes of limits and calculus load the analysis theories.

## Writing an exercise

- *The topic.* A topic is a folder `NN-name/` with its scene in `NN-name/theory/`. The scene loads
  the theories of Kurt it needs and declares the topic's symbols. Its header lists the symbols and
  the rules by their labels. The scene states the rules with `use` or `def`. What follows from the
  rules and is only a tool, not an exercise, is proved in the scene (for example "knight" in
  island.kurt).
- *The exercise.* An exercise `N-name.kurt` loads its scene (`load theory/NAME`) and declares its
  constants. It states each part as a `show` with a proof that is `todo`. Its premises are the left
  side of the statement (`show P ∧ Q ⇒ R`), not axioms, because a file checked with `--strict`
  can't have `use`. The comments pose the question and give hints where a first step is not
  obvious.
- *The solution.* Each exercise has a solution, the same file with the `todo`s replaced. The
  solutions are not published, so that the exercises can be used in a course. Teachers can ask the
  author for them.

The test `tests/test_exercises.py` checks the scenes and checks that each exercise runs with its
`todo`s. Where the solutions are present, it grades each one with `scripts/grade_exercise.py`.
