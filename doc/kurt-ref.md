# The Kurt Programming Language Reference

**Author:** Stefan Harmeling (implementation); this reference describes the current behaviour of `src/kurt/kurt.py`.

---

This is a reference for the current behaviour of Kurt: what each keyword
does, what the grammar allows, and what is and isn't checked. It describes
things as they are, not as they're planned to become. The logic itself -- which symbols are variables,
when a line follows, what a block proves, what crosses a file boundary, who may postulate -- is
specified in `kurt-spec.md`, short and normative. To learn Kurt hands-on, start with the tutorial,
`tutorial/00-check-a-proof-file.kurt`, or the keyword lessons, `keywords/00-true.kurt`, instead; this
document is for looking things up once you already know roughly what you're
looking for.

Every claim below was checked against the interpreter while writing this
document (`kurt <file>.kurt`, or `kurt` interactively), not just read out of
the source.

## 0. The goal of Kurt

People who write programs can run their code and find out within seconds whether it does what
they meant. A proof on paper lacks this loop: a reader checks it, often days later. Proof
assistants give immediate feedback, but the proofs they check are often hard to read. Kurt is a
proof language in which a proof is readable, structured and checked at the same time. Each line
states one claim. Blocks for assumptions, cases, arbitrary objects and witnesses are indented, so
the structure of the argument is visible on the page. Kurt checks every line and says why it
holds, or which premise is missing. There are no tactics or rule names to learn: Kurt finds the
rules in the theories the proof loads.

Kurt is made for the reader of a proof, whether the proof comes from a person or a machine. As
machines get better at finding proofs, it matters more that people can read and understand them,
one step at a time. A checker that only answers *accepted* says that a claim holds, not why. Kurt's
output explains the proof line by line, and `--foundation` (§1) says on what a theorem rests: its
axioms, definitions, admitted steps and computed steps. Whoever writes proofs, or learns to write
them, gets the feedback that tests give to programmers. The message for a failed line names the
rules that came closest and their missing premises. It tells the writer what to add next, a person
or an AI agent alike (most of the larger proofs in `proofs/classics/` and `proofs/mafi1/` were
written by agents this way).

Lean, Isabelle, Coq, Mizar, Metamath and others exist to formalize substantial mathematics: large
libraries, strong automation, decades of engineering behind each. Kurt does not compete with them
on that, and measured against that goal it looks small. Its goal is the readable proof.

That goal is why Kurt's search finds and reports *one* inference step per line (§6.1), rather than
letting a tactic or an automated solver jump from premises to a conclusion in one call. A tactic
that closes a goal in one step can save real work, but the file does not contain the steps it took
for a reader to check. One step need not be a small step: a lemma, proved earlier or stated with
`use`, makes a long argument a single step. So the writer chooses how much detail a proof shows
(`proofs/classics/infinitely-many-primes-short.kurt` is Euclid's proof at the length of the proof on
paper). What Kurt rules out is a step that the file does not show. It is the discipline of refusing
to write "clearly" or "obviously" in a proof on paper, made the checked default.

The price is real and stays real: no large library of already-formalized mathematics, and limited
automation. The kernel itself (`doc/kurt-kernel.md` §7) is independent of the *search's reasoning*.
Unification, substitution, alpha-equivalence and binder handling are separately implemented in the
kernel and cross-tested against the search's versions. But both still call the same parser, and
the same `flat`/`sym`/`calc` rules for when two terms count as equal. A bug in either of those would
fool the search and the kernel identically, which the kernel's own independent checks can't catch.
Metamath's and HOL Light's kernels keep that part inside (or checked by) their own minimal trusted
core instead, so it isn't shared with whatever found the proof. Kurt traded this for a checker
whose logic, grammar and notation are readable `.kurt` files, not as a stage on the way to becoming
a system like those. The export to Lean (`--lean`, §1) is an independent check of a whole proof
from outside.

### 0.1 Where Kurt goes beyond many-sorted first-order logic

The logic under Kurt is classical first-order logic with equality and sorts (`doc/kurt-spec.md`; the
soundness argument is in `doc/kurt-kernel.md` §8). Everything below is *added* to that core, or changes
how it is used. For each: what it is for, what it buys, what it costs, and the alternative that Kurt did not choose (a plain many-sorted logic,
another proof assistant, or leaving the addition out).

**Schematic variables (`%A`, `$x`, `$$x`; §3.2, §5.1).** A fact's free variables stand for all its
instances; `%A` ranges over statements, `$x` over terms of a sort, `$$x` over terms of any sort.
*Use:* modus ponens, induction, the rules of `∀` and `∃` are one line of Kurt each, not meta-theorems.
*Pro:* the rules of logic are readable and are data, like the rest of a theory. *Con:* no model
interprets `%A`: a fact with `%A` is read as the set of its instances, so the soundness argument is about
instances, and a wrong rule that a user adds with `use` can make a theory inconsistent (the kernel checks
steps, not axioms; `--foundation` lists what a fact rests on). *Alternative:* rules are meta-level objects of
a Hilbert- or natural-deduction system written outside the language.

**Sorts, their order and overloading (§5.2).** `sort complex real`, `real _+_ 0 1 2`: a subsort is a subset;
an operator may have several signatures along one chain of sorts; a symbol's sort is that of its first
sorted use, and then final; a file may set one `default` (once, at its top level). *Use:* type errors without proofs, and `+` for
`real` and `complex` alike. *Pro:* a rule written once holds at every sort (`$$x`). *Con:* the user must know
that a sort is final once used; only chains, no retracts and no subsorts defined by a property (`Pos ⊂ real`
is a set, not a sort); the checker needs the sorts of every symbol (inferred, but sometimes a `set A` is
needed before the first use). *Alternative:* a single sort, with the sorts as unary predicates (`Real x`), or
a type theory.

**Variables that nobody declared (§3.2, §3.4).** A name in a claim that no `var`/`const`/`prop`/`sort`
declaration covers is added as a constant (or, in a statement place, a statement) at its first use, and
`let`/`pick` introduce constants in blocks. *Use:* a proof reads like the proof on paper. *Pro:* no
declaration boilerplate. *Con:* a typo is a new constant (`--strict` makes it an error; the replay output
lists what was added). *Alternative:* every symbol declared with its sort before use.

**Binders with conditions, lists and a binding power (§4.4).** `∀ x > 0 P`, `∃ x ∈ A, y ∈ B P`,
`sum k (1, n) f(k)`; `binder SYMBOL POWER` says how far the body reaches, `nested` that a list of variables
nests. *Use:* the notation of mathematics on paper, and the same for `sum`, `lim`, `integral`, `{x ∈ A | P}`. *Pro:*
conditioned quantifiers have rules of their own (`∀ x > 0`), so a step is not "unfold the condition, then
instantiate". *Con:* each binder's rules are axioms of its theory (the audit lists them); the condition
syntax is a convention the parser must agree on with the kernel (it does, one implementation). *Alternative:*
only plain binders, with the condition written out in the body, as `∀ x (x > 0 ⇒ P)`.

**Substitution in rules (`sub`, §6.2).** Capture-avoiding substitution may be written in a rule schema,
`sub x t P`. *Use:* induction, the quantifier rules and `∃`-introduction as single lines. *Pro:* these
rules are stated exactly once, in the language. *Con:* `sub` is only allowed in `use` and `def` (in a claim
it would only stand for its own result), and capture-avoidance is a part of the kernel to trust
(`doc/kurt-soundness.md` §3). *Alternative:* substitution as a meta-operation in the implementation.

**Equality modulo `flat` and `sym` (§4.5).** An operator may be declared associative and commutative;
two terms are the same step if their normal forms are. *Use:* `a + (b + c)` and `(c + b) + a` need no proof.
*Pro:* no step blocked by bracketing or order. *Con:* the parser and the kernel share these normal forms:
a bug there would fool both (§0 above); the declarations must be true of the operator (a `sym` on `-`
would make a theory inconsistent: the loaded theories declare only laws they prove or audit). *Alternative:*
rewrite with the laws of associativity and commutativity, one line each, which a theory gets in Kurt too
by not declaring `flat` and `sym`.

**Exact computation (`calc on`, once at the top level of a file, §10).** Numerals are computed exactly (integers, fractions, powers), a fact that
computes to the goal closes it, and `2 + 3 < 6` needs no proof. *Use:* the arithmetic of a proof stays
out of sight, as on paper. *Pro:* readable proofs. *Con:* the kernel recomputes every such step, so it
contains a calculator (its own part of the trusted code); only the operations of the calculator count
(`CALCULATOR_OPERATIONS`), so a computation is never a surprise but the list is a boundary the user meets.
*Alternative:* a theory of numerals with axioms for every sum and product, or a decision procedure. The
first is Kurt without `calc on`, the default.

**Operator variables (§5.4).** `var ⋆`, with `notation _⋆_ 70 70`, stands for an operator; a definition
with an operator parameter, `group(G, _⋆_, e, ι_)`, unfolds into first-order formulas about the operator
it is given. *Use:* algebraic structures without namespaces and without type classes. *Pro:* the definition
of a group is one definition for all groups. *Con:* an operator is not an object, so the structure itself
cannot be quantified over (no "for every group"; one writes a rule per theory); a schema, not a formula.
*Alternative:* quantifying over operations (second-order logic), or a theory parametrized by its operations
and instantiated per structure (Isabelle's locales, Lean's structures and type classes).

**Statements are not terms (§5.1).** Statement places are declared (`prop`); a statement is not an
object; binders range over terms; there is no choice operator (ε), and the one description operator, logic.kurt's
`the x P(x)`, says something only where exactly one x has P(x) (§4.4). *Use:* the logic stays
first-order. *Pro:* every step is a fact about objects, and the soundness argument stays short. *Con:*
no `Prop`-valued functions, no `if P then a else b`, no `ε`; some proofs on paper need a theory
(the characteristic function by cases). *Alternative:* the higher-order encodings (`proofs/logic-encodings/`).

**Partial functions are total (`a / 0`).** `a / 0` is some object, and the rules carry the conditions:
`b ≠ 0 ⇒ (a / b) * b = a`. *Pro:* no sort of the nonzero numbers, no hidden assumption (as in Lean).
*Con:* `1 / 0` is some number that nothing is known about, and a writer who forgets the condition finds the rule does not
apply -- the failure explanation says which condition is missing. *Alternative:* a sort of nonzero numbers, or
a guard in every term.

**Definitions (§6.2).** `def` is a conservative extension and is checked (a new symbol, no recursion
through itself, the body's free variables are the parameters); `def` in a block is local to it. *Pro:*
a definition can not make a theory inconsistent. *Con:* no recursive definitions (§11.1: a recursive function is
introduced by its equations as `use` axioms in a theory, with a Lean proof or as an `axiom` in the audit).
*Alternative:* an inductive-definition principle in the logic.

**Natural-deduction blocks and chains (§9, §4.6).** `assume`, `case`, `let`, `pick`, `proof`/`qed`
mirror the rules of natural deduction; a chain `a = b`, `  < c` is a calculation. *Use:* a proof is
laid out the way a person writes it. *Pro:* the indentation is the structure; a block closed wrongly is a
layout error. *Con:* the layout is part of the syntax (a writer must learn it), and a statement that
runs over several lines needs an open bracket or an operator at the end of the line (§2.1). *Alternative:*
a linear list of formulas with line numbers and justifications.

**Search with a certificate for each step (`derive_expr`, `kernel_verify`; `doc/kurt-kernel.md`).** The
search finds *one* step per line and the kernel checks it again without search; a step it rejects stops
the file. *Use:* immediate feedback for each line without trusting the search. *Pro:* the trusted part
is small (kernel plus parser), and the failure explanation can use the search freely. *Con:* a second
implementation of unification, substitution and alpha-equivalence has to be kept in step with the
search (the differential run and the fuzzer exist for that), and a single step is all the search
offers (no tactics; deliberate, §0). *Alternative:* tactics and a proof term, as in Lean or Coq.

**Theories are files (`load`, `local`, §8).** Rules, grammar, sorts and notation live in `.kurt` files
that a proof loads; only labelled facts and the symbols they need cross a file boundary. *Pro:* the logic
is data, a reader can open, read and change it, and no theory is built into the program. *Con:* no
namespaces (§11.2), so the syntax of a symbol is declared by one file only (another file may add
signatures, as complex.kurt does for `+`); the load time of a theory is a cost for
every file that uses it (`load number` takes a few seconds). *Alternative:* a built-in library with fixed names.

**Visible gaps and errors as tests (`todo`, `expect`, `--foundation`, §6.3, §9.6).** An unfinished step is
admitted visibly and every report lists it; an `expect "ProofError"` checks that an error happens; each
fact reports what it rests on. *Pro:* an unfinished proof can not pass for a finished one; a rule of
the checker has a regression test written in Kurt. *Con:* a `todo` is a hole the whole file depends on
until it is filled; nothing prevents a writer from leaving one (every report and `--foundation` list them, and `--strict` counts them). *Alternative:*
`sorry` that only a warning shows.

**Budgets (§1).** The search for a line has a time budget (60 s on the command line, 30 s in the editors);
a line that runs out of it fails with a `ResourceError`, neither proved nor refuted. *Pro:* a check always
ends; a garbled statement can not hang an editor. *Con:* a proof that needs more time fails on a slow
machine until the budget is raised (`--budget`); a `ResourceError` is no verdict. *Alternative:* no limit.

**Export to Lean (`--lean`).** A checked proof is exported as Lean, step by step from its certificates;
the rules of a theory with a `lean` line are theorems, the others axioms. *Use:* a second, independent
check, and the audit of the theories. *Con:* not every file exports (finite sets, some linear algebra,
`sorry`); the export is checked by Lean 4 with Mathlib, a toolchain the user may not have. *Alternative:* the
checker alone.

## 1. Running Kurt

    kurt                        # start the interactive shell (a REPL)
    kurt path/to/proof.kurt     # check a proof file, then exit
    kurt -i path/to/proof.kurt  # check the file, then drop into the shell (after an error: at the failing line)
    kurt -d path/to/proof.kurt  # also print debug information
    kurt -v                     # show the version, then the path of kurt.py and its fingerprint (also `-V`, `--version`)
    kurt -p DIR path/to/proof.kurt   # also search DIR for `load`ed theories
    kurt -s path/to/proof.kurt       # strict, for grading (see below)
    kurt -a path/to/proof.kurt       # all errors, not only the first (also `--all-errors`, see below)
    kurt --budget 10 path/to/proof.kurt  # at most 10 s of search per line (see below; by default 60 s, 0: no limit)
    kurt --profile path/to/proof.kurt    # after the check: the slowest lines, with their time and search steps
    kurt -r N path/to/proof.kurt     # set the comment/reason column to N (default 42)
    kurt --no-kurtc path/to/proof.kurt   # neither write nor use `.kurtc` files (see below)
    kurt path/to/proof.kurtc             # the certificates of proof.kurt, readable (see below)
    kurt --deps path/to/proof.kurt       # the files it loads, and their certificates (see below)
    kurt --json path/to/proof.kurt       # the result as JSON, for graders and editors (see below)
    kurt --unused path/to/proof.kurt     # check, then name the lines of the proofs that nothing cites (see below)
    kurt --foundation path/to/proof.kurt # check, then show what each of its facts rests on: axioms, definitions, todos (see below)
    kurt --foundation gauss proof.kurt   # ... only for the fact "gauss" (or at a line: --foundation 12)
    kurt --latex path/to/proof.kurt      # the checked file as a document, proof.tex (also --markdown: proof.md; see below)
    kurt --lean path/to/proof.kurt       # ... as a Lean 4 file, proof.lean (a prototype; see below)
    kurt --lean proof.kurt -o -          # -o FILE: to FILE instead, -o -: to the standard output
    kurt --annotate path/to/proof.kurt   # ... as a Kurt file with each line's reason as a comment, proof.annotated.kurt (see below)
    kurt --no-line-numbers proof.kurt    # the output without the source line numbers in front
    kurt --all-lines proof.kurt          # the output with the empty and comment lines of the file too
    kurt --share path/to/proof.kurt      # the playground link of the proof (its text in the link; see below)
    kurt --unshare LINK > proof.kurt     # the proof of such a link, back (see below)
    kurt --lsp                           # a language server for editors (see below)

**In the browser:** the playground, [www.kurt-lang.org](https://www.kurt-lang.org), runs the same
Kurt, checked as you type, with the tutorial, the keyword lessons, the exercises, the theories and
the proofs of a lecture (mafi1) and of the paper (classics, natural numbers, analysis) in its menus. A link can open one of these files:
`https://www.kurt-lang.org/#file=` followed by its path in the playground, e.g.
`#file=exercises/01-knights-and-knaves/2-two-islanders.kurt`,
`#file=tutorial/02-prove-an-implication.kurt` or `#file=theories/set.kurt` (`&line=12` after it: at that line); it shows the
file's current version, and an exercise loads its scene. "Copy link to this proof" (in the menu
File) gives such a link for a file opened from a menu, as long as it is unchanged; for an edited
one, the link contains the text itself.

If no filename is given, Kurt starts the shell directly. If a filename is
given without `-i`, Kurt checks the whole file, prints `Proof checked` (or,
if any `todo`s are left, `Proof almost checked: N todos.` plus a list of
where they are) and exits with code `1` if checking the file raised an
error (`0` otherwise) — so a script (CI, an autograder) can tell a failed
check from a successful one without scraping stderr text. Leftover `todo`s
still exit `0` (a `todo` is a deliberate, self-reported placeholder, not a
failure), and errors raised only while typing at an interactive shell
session don't affect the exit code either.

**All errors (`-a`/`--all-errors`):** by default, a check stops at the first error. With `-a`,
it goes on after an error in the checked file, so it finds all errors that don't depend on each
other; each is printed when it is found, the lines after it get their reasons as usual, and the
file ends with `Proof not checked: N errors.` (exit code `1`). To go on, Kurt does internally
what a writer would do to get past the error -- the file isn't changed:

- a formula that can't be derived is admitted, as `todo` would (so the lines that use it don't
  fail because of it);
- a block that doesn't close -- a proof whose goal isn't reached, also at the end of the file --
  is closed anyway, and its claim counts as admitted (any other block is discarded, as `break`
  does); the line that closed it is then checked on its own;
- a claim without a proof counts as admitted;
- any other line (one that can't be read, a wrong use of a keyword, a type error) is dropped, as
  in the shell; if it opens a block, the block is skipped too, and so is the `proof` of a `show`
  that can't be read. A dropped line may cause later errors (e.g. a `def` that failed).

The admitted lines are errors, not `todo`s: they aren't listed as `todo`s, the file gets no
`.kurtc`, and the result is failed. Some errors still stop the check: an error in a file it
loads (and on a `load` line), anything inside an `expect` block (there the error is the expected
result; §9.6), and a `KernelError`. The editors (`kurt --lsp`) and the playground show all errors
by default; from Python, `kurt.RunConfig(all_errors=True)`, and `CheckResult.errors` lists them
(`error` is the first one).

**Where a proof is slow (`--profile`):** `kurt --profile proof.kurt` checks the file as usual and then prints, on
stderr, its ten slowest lines with the time, the search steps and the kernel's part of the time of each (the `load` line has
the time of the files it loads, cached files cost nothing; the search of a failed line, which explains the failure, counts
on that line):

    the slowest lines of proof.kurt (1.37 s in all; seconds, search steps, and the seconds of the kernel in them):
        0.85 s        0 steps   0.00 s kernel      1  load logic, number
        0.40 s     1200 steps   0.02 s kernel     14  x + y = y + x

From Python, `kurt.RunConfig(profile=True)` fills `CheckResult.profile` (also in `--json`): a record `file`, `line`,
`seconds`, `steps`, `kernel` (seconds) for each line. The editors (`kurt --lsp`) mark a line that took 2 s or more with an Information
diagnostic (`slow line: 2.4 s, 5300 search steps`) and write the time into the hint at its end. An editor that asks for it
(the initialization option `heat`: VS Code's `kurt.heat.enabled`, on by default) also gets two notifications: `kurt/progress` (the line being checked,
at most ten times a second, for tinting the lines done and the line at work) and `kurt/profile` (time, steps and kernel seconds of each line, after the
check, for a heat map of the lines). `kurt/cancel` (with `uri`) from the editor stops the check that runs, at its next step (the editor is told
by `kurt/progress` with `done` and `cancelled`); VS Code's status item shows `Kurt: checking 12/84` and a menu with the cancel.

**Budgets (`--budget SECONDS`), and cancelling a check:** the search for one line normally takes
a fraction of a second, but a false claim among many facts can take minutes (the search tries
every combination before it gives up). A budget stops it: `kurt --budget 10 proof.kurt` allows
each line 10 s of search; a line that takes longer fails with a `ResourceError`:

    ResourceError: the search for this line stopped after 10 s, its budget -- the line is
    neither proved nor refuted; a larger budget may decide it (...)

It is a kind of its own, apart from a `ProofError` (a rejection): the budget says nothing about
the line, only that the search didn't finish. A budget never changes which steps are accepted --
it only stops the search early -- and the kernel isn't involved. With `--all-errors`, the check
goes on after it as after a `ProofError` (the line is admitted, see above); `expect` can't name
`ResourceError` (as it can't name `KernelError`), so a proof file can't depend on a budget, and an
`expect "ProofError"` whose line runs out of budget is an error, not confirmed. The command line
allows 60 s per line unless `--budget` says otherwise (`--budget 0`: no limit); the editors (`kurt --lsp`) allow 30 s per line (the
initialization option `budget`, 0 for none), the playground the same, and
`scripts/grade_exercise.py` too (`--budget SECONDS`). The budget applies to every line checked,
also in the files a proof loads.

From Python: `kurt.RunConfig(time_limit=10)` (seconds; the default is the command line's 60 s, `time_limit=None` for no budget), `kurt.RunConfig(step_limit=5000)` (steps
of the search: a goal against one fact, or a premise against the facts -- about 1000 to 4000 a
second, the same on every machine), or both; `CheckResult.exhausted` says that a line's budget was
used up (its `errors` entry has the kind `ResourceError`), and so does the JSON of `--json`. A line
without a verdict is a result of its own: in the events of `--json` it is an `undecided` event, not
an `error`; the editors show it as a warning, not an error; and the grader's outcome is `NOT DECIDED`
(exit code 2) when nothing else is wrong.
`kurt.RunConfig(cancel=f)` asks `f()` at every step and every line, and stops the check with a
`ResourceError` at the current line when it returns true (`CheckResult.cancelled`; the lines after
it are not checked, also with `all_errors`) -- e.g. `cancel=event.is_set` for a `threading.Event`
another thread sets. The language server uses it to stop the check of a text that was edited
meanwhile (before, the check of the new text waited for it), and the client's `$/cancelRequest`;
an embedder of the server sets `LanguageServer.cancel = f` to stop its check the same way (the
playground: `f` reads a flag in a `SharedArrayBuffer` that its Cancel button sets, so its worker,
busy with the check, needn't be killed).

**Progress, from Python:** `kurt.RunConfig(progress=f)` calls `f` with a dict when a file starts,
at each of its statements and when it is done: `file`, `line` (of `lines`), `index` of `files`
(the files checked so far -- a theory that the session has checked before and that didn't change is not
checked again) and `done`. The playground shows it as a progress bar.

**Strict mode (`-s`/`--strict`), for grading:** the checked file (and any
file it loads that isn't trusted) may not contain `use` or `todo`, nor the claims `flat`, `sym` and `builtin` (nor `save`), a `chain`
there needs its rules proved before it (§4.6), and every symbol must be declared before its use (§3.2) — everything has to be proven from the theories that come with Kurt, or
from the ones found in a `-p DIR` directory (e.g. an exercise's axioms, as
given by the teacher). Those are the *trusted* theory files; `use` inside a
`sandbox` or `expect` stays allowed, since their content is discarded. It
is a command-line switch rather than a statement in the file, so that the
file being graded can't switch it off.

**Certificates of a file (`.kurtc`):** after a file checks completely (no error, no `todo`), Kurt
writes `foo.kurtc` next to `foo.kurt` (if the directory is writable) -- the certificates of its
claims (§6.5), in JSON, with the hash of the file and the files it loads. When `foo.kurt` is
checked or loaded again, unchanged, each claim first tries its stored certificate: rebuilt with
the facts as they are now (a step of the line itself that it cites, `17a`, from its own stored
certificate first; one found while `calc on` computed the line is tried in that pass only), and checked by the kernel; only if that doesn't work, Kurt searches
as usual. So the output is the same, it is just faster (for the proof files of this repository,
up to five times). A `.kurtc` can't make Kurt accept anything the kernel doesn't check -- a wrong
or outdated one only costs the time of the search -- so it is also used with `--strict`. Kurt
writes and uses `.kurtc` files when run as `kurt` (the command line or shell); from Python, only
in a session with `kurt.RunConfig(kurtc=True)` -- for a text (`check_text`), only for the files it
loads, not for the text itself. `kurt --strict foo.kurtc` checks `foo.kurt` with the same options
as `kurt --strict foo.kurt`.

The theories that come with Kurt come with their certificates: the package has them next to the
theories, and the single-file `kurt.py` embeds them (`scripts/build_certificates.py` makes them).
In them, a theory of Kurt is named `<kurt>/propositional.kurt`, not by where it is, so they fit wherever
Kurt is installed. If a theory's directory isn't writable, its new certificates go to the cache
directory (`$XDG_CACHE_HOME/kurt`, or `~/.cache/kurt`). A `.kurtc` that is up to date isn't
written again. (Without them, `load divisibility` in the single-file `kurt.py` took 8 s each time,
1.2 s with them.)

`kurt --json foo.kurt` checks the file and prints the result as JSON (exit code as above): `ok`,
`complete` (also no `todo` left), `error`, `error_kind`, `error_line`, `failure` (why a step
failed, §6.1), `errors` (each with its `kind`, `line`, `column`, `message`, `failure`, and the
`file` for an error in a file it loads; with `--all-errors` all of them, else the one), `exhausted`
and `cancelled` (a budget was used up, the check was cancelled; see above), `todos`,
`loaded` (the files it loaded, also through other files), `foundations` and `profile` (see `--foundation` and `--profile`), the text `output`, and `events`, each printed line as a record -- the
source `line`, its `id` (`5`, `5a`, `11-13`), its `kind` (`step`, `claim`, `open`, `close`,
`assumed`, `load`, `declaration`, `expect`, `error`, `undecided` (a `ResourceError`: no verdict), `text`, `other`), `level`, `text`, its `reason` as printed, the
`rule` and the lines it `uses`, its `label`, the user's `comment`, and where they apply its
`steps` and `schema`, `cites` (everything a step by an instance of a rule cites) and `chain` (for a line
that continues a chain: the line of its left side); an `error` (or `undecided`) event has its `error_kind` and `failure`:

    {"line": 5, "id": "5", "kind": "step", "level": 0, "text": "B", "reason": "5 by rule(4)",
     "comment": "modus ponens", "rule": "rule", "uses": ["4"]}

From Python, the same comes from `kurt.check_file(path)` or `kurt.check_text(text)` (a
`CheckResult`, with `.events` and `.to_json()`). A text is never trusted (under `strict`, it may
not `use`), whatever name it is given -- trust comes from where a file is read. One exception, for
the editors and the playground: a text that is exactly the text of a theory of the running Kurt
(saved, unchanged), under its path or any other name, is that theory, trusted like it (it declares
what `load` of the theory declares); a changed text is not. Like the command
line, the module refuses to check under `python -O` (which removes Kurt's internal checks).

The options of a check are a `kurt.RunConfig`, given to a `kurt.Session`
(`s = kurt.Session(kurt.RunConfig(strict=True))`, then `s.check_file(path)` or
`kurt.check_text(text, session=s)`): `strict`, `paths` (trusted theory directories, as `-p`),
`search_cwd` (`load` also looks in the working directory; `False` for the grader), `untrusted_paths`
(directories searched first, without trust), `overlays` (pairs of an absolute file name and a text
that `load` reads instead of the file: an editor's unsaved text), `kurtc`, `comment_indent`,
`line_numbers`, `all_lines`, `all_errors`, `time_limit`, `step_limit`, `cancel`, `progress` and
`profile` (see above). A session keeps what it has checked between its checks; it runs one check at
a time per process. `Session.check_file` and `check_text` also take `certificates=True` (fills
`CheckResult.certificates`, the certificate of each line as `cert` shows it; not in `to_json`) and `foundation=True` (below). `kurt.Shell(config)` is the shell as an
object, for the playground and the editors: `start_text(text)` or `start_file(path)` checks a proof
and stops where `kurt -i` would (its first `breakpoint`, its failing line, or its end; `stopped` says
which), `feed(text)` checks more lines there and returns what Kurt prints (`accepted` lists the lines
it accepted), and `next_steps()`, `completions(line, word)` and `summary()` say what the shell would.

**Does the file prove a given theorem?** `ok` and `complete` say that the file checks (an empty
file is complete), not what it proves. `result.proves(statement, label=None)` says whether the
file proves `statement` at its top level: derived in this file by steps that rest on no
admission -- not a `use` or `def`, not a `todo` or a claim whose proof contains one (anywhere
in the proof, needed or not) or uses a fact that was admitted (a `todo F` before it, a claim
admitted after an error with `--all-errors`), not a fact of a loaded file, not a claim that is
withdrawn (`break`) or only proved inside a block. With `label` (or a label written in the
statement, `proves('A ⇒ B "ab"')`), the fact must carry that label; without one, any label
will do. The statement is written as Kurt reads it, with or without `show`, and is read in the
file's final context: `A ⇒ B` and `A implies B` are the same statement, `A ∧ B` and `B ∧ A`
too (`∧` is `sym`), and a statement the file can't read (a notation it doesn't declare) is one it
doesn't prove. `result.proof_of(statement, label=None)` says how the file states it:
`'proved'`, `'admitted'` (a `todo`, or a proof that rests on one or on an error), `'assumed'`
(`use`, `def`), `'loaded'` (a fact of a file it loads, not proved here), or `None` (not stated
at the top level); when it is stated more than once, the best counts. `result.loaded` lists the
files the check loaded, directly or through other files, by their paths -- a grader checks it
against the files a solution may load (`scripts/grade_exercise.py`: only what the exercise
loads; a file that states the answer is no proof, even if the solution derives the answer from it
in one step). Neither says anything after a check that stopped at an error (`proves` is false,
`loaded` empty); with `all_errors`, the check runs to the end, and `proves` tells the claims
whose proofs are sound from the ones admitted after an error.

    >>> result = kurt.check_text('load propositional\nprop A, B\nshow A ∧ B ⇒ A "a"\nproof\n    assume A ∧ B\n        A\nqed\n')
    >>> result.proves('(A and B) implies A'), result.proves('A ∧ B ⇒ A', 'b'), result.proof_of('A')
    (True, False, None)

**A proof as a link (`--share`, `--unshare`).** The playground's "Copy link to this proof" (menu File) makes, for an edited proof, a link that
holds the whole proof: `https://www.kurt-lang.org/#proof=CODE`, where CODE is the text of the file as
UTF-8 bytes in base64 with `-` and `_` instead of `+` and `/`, without the `=` padding (no
compression, nothing secret: anyone can read it; an optional `&folder=tutorial/` after it says
where the proof's `load`s find their files). `kurt --share foo.kurt` prints that link for a file
(it doesn't check it), and `kurt --unshare LINK` prints the proof of a link, or of the bare
CODE, so that `kurt --unshare LINK > foo.kurt` gives a file to check. A very long proof makes a
link that browsers and chat programs may cut (a few thousand characters): for a file that the
playground has, `#file=exercises/01-knights-and-knaves/2-two-islanders.kurt` is short.
The same without Kurt, in Python:

    import base64
    def share(text):                  # the link of a proof
        return 'https://www.kurt-lang.org/#proof=' + base64.urlsafe_b64encode(text.encode('utf-8')).decode().rstrip('=')
    def unshare(link):                # the proof of a link
        code = link.split('#proof=')[-1].split('&')[0]
        return base64.urlsafe_b64decode(code + '=' * (-len(code) % 4)).decode('utf-8')

or in a shell, `python3 -c "import sys,base64; print('https://www.kurt-lang.org/#proof=' +
base64.urlsafe_b64encode(open(sys.argv[1],'rb').read()).decode().rstrip('='))" foo.kurt`.
(In the library: `kurt.kurt.share_link(text)` and `unshare_text(link)`, which also gives the folder.)

**What a fact rests on (`--foundation`).** `kurt --foundation foo.kurt` checks the file and then
shows, for each fact at its top level, its class -- `axiom` (`use`),
`definition` (`def`), `todo`, or `theorem` (a proved line, or a `show` with its proof) -- and, for a
theorem, what it rests on: the `use` axioms and `def`s that the steps of its proof cite, directly
or through the facts they cite, by file; the `todo`s that admit a step; the steps computed by the
calculator (`calc on`), with the symbols' bindings and the file whose `builtin` made them
(`` `+` add, `=` eq of number.kurt``). A fact without a label is named by its line (`line 12`), with
its statement in its own heading: an unlabelled `use` is an axiom of the file like a labelled one
(only it isn't exported). Found by walking the certificates of
the steps (§6.5): through the blocks (a block's result rests on what its last line rests on; the
block's own assumption is discharged when it closes, so it is no postulate), and into the theories
it loads (a loaded theorem brings what it rests on in its file). A theorem with no `todo` behind it
is *established, relative to* these axioms and definitions; one with a `todo` (or, with
`--all-errors`, a line admitted after an error) is *accepted relative to* it. The class of a fact
stays what it is (§6.3.1): `use` is an axiom, also where it could be proved. After the facts, the
reverse: each postulate with the facts that rest on it -- for a change of an axiom, this is who is
affected. For whoever chooses a trusted set of theories (a reviewer, a teacher): which `use`s a theorem really needs.
`kurt --foundation LABEL foo.kurt` (or `kurt foo.kurt --foundation LABEL`) shows one fact, found by its
label or its line: a theorem with what it rests on, an axiom, definition or `todo` with the facts of the
file resting on it. In an editor (`kurt --lsp`), the hover of a theorem at the top level says it in
one line: "**rests on:** 2 axioms of gauss.kurt, 3 axioms of natural.kurt, 1 def, the calculator, no todo";
each file name is a link to the first of its axioms used.

    gauss.kurt: what each fact at its top level rests on

    "gauss" (line 12, theorem): established, relative to 4 axioms, 1 definition and the calculator
        gauss.kurt: "sum-def" (line 5), line 14 computed by the calculator (`+` add, `=` eq of number.kurt)
        natural.kurt: "induction" (line 40), "plus-zero" (line 22), ...
        equality.kurt: "equal-elim" (line 23)

    each postulate, and the facts above that rest on it:
        ...

The rules a `chain` declaration stands for appear as `` the rules of `chain = < <=` ``. From Python,
`kurt.Session().check_file(path, foundation=True)` (and its `check_text`) fills `CheckResult.foundations`, one record
per fact -- `label`, `line`, `file`, `text`, `class`, `status` (`established`/`accepted`, or the class
of an axiom, definition or `todo`) and `rests_on`, each postulate with its `kind` (`use`, `def`, `todo`,
`calc`, `admitted`), `file`, `line`, `label` and `text` (and for `calc`, `bound_in`: the files of its
bindings) -- and `result.foundation("gauss")` finds one by
its label (or line); `kurt --json` includes them as `foundations`. Nothing is stored for this: it is
computed from the certificates after the check, so it costs nothing where it isn't asked for.

`kurt --lsp` is a language server (the Language Server Protocol, over
stdin/stdout) for editors -- VS Code (the extension of kurt-syntax), Emacs
(Eglot), and Neovim. A file is checked when it is opened and saved. A client
can request debounced checks while typing. Errors and `todo`s appear as
diagnostics at their lines, the reason of each checked line appears at its end
(an inlay hint) and on hover; what a line prints besides a reason (`builtin`, `infix`,
`theory` without arguments, `cert 14`, ...) appears on hover too (its first 60 lines); a line
without a certificate says on hover what it does, with its own symbols (`var a, b`: "`a`, `b`
stand for anything ..."; `notation _^_ 75 74`: right-associative; `calc on`, `tex`, ...); a theorem
at the top level says what it rests on ("rests on: 3 axioms of propositional.kurt, 1 def, no
todo", see `--foundation`). A line
inside a proof that nothing cites is greyed out (a hint with the LSP tag "unnecessary", as an
unused import), and `kurt --unused` names these lines: backwards from what must stay -- the
top-level lines, the labelled ones, `qed`, and a proof's last line that is its goal -- along what
each step cites; a block's result cites the block's last line and its first, so a block whose
result nothing needs is greyed out entirely. A line that restates a block's result (`∀ x Q(x)`
after a `let` block), an assumption, or the line before it isn't greyed out: it helps the reader,
and the hover says that Kurt doesn't need it. Only lines of `proof`, `assume`, `let`, `pick` and
`case` blocks are reported, and only of a file without errors; "nothing cites it" isn't "it could be
deleted" (a step may be found without citing a line that helped). And
completion knows the state at the cursor (the
next step, the value after `=` with `calc on`, LaTeX shortcuts, theories, and
names). Positions use the LSP's UTF-16 convention, so mathematical symbols
before a completion or hint do not shift it.

The initialization options are `theoryPaths` (additional trusted theory
directories), `strict`, `allErrors` (all errors of a file, the default; `false`:
only the first, as `kurt` without `-a`), `budget` (seconds of search per line, 30 by
default; 0 for none; a line that takes longer gets a `ResourceError` diagnostic, a warning (no verdict), see
"Budgets" above), `checkOnChange` (also accepted as
`checkOnType`; off by default), `checkOnChangeDelay` in seconds (0.3 by default), and `heat` (the
notifications `kurt/progress` and `kurt/profile`, above). A check of a text that is edited while it
runs stops at its next step. The request `kurt/check` (with `textDocument`) checks a document at
once and answers `{"ok": ...}`. The directory of the edited file is searched
first but remains untrusted; only an explicit theory path grants trust. When an
open document loads another open document, Kurt checks the current unsaved
text of the loaded document. Closing a document clears its diagnostics.

`kurt --deps foo.kurt` shows the tree of the files that `foo.kurt` loads (read from their `load`
lines, before anything is checked), each with the state of its certificates and the dates of the
file and its `.kurtc`:

    gauss.kurt  -- certified  (file 2026-09-29 06:11, certificates 2026-09-29 06:13)
    └─ analysis.kurt  -- certified  (file 2026-09-28 16:11, certificates 2026-09-29 06:13)
       └─ natural.kurt  -- out of date: the file changed since  (file 2026-09-29 07:02)
          ├─ set.kurt  -- certified, but logic.kurt changed since  (...)
          ...

"certified, but ... changed since" means: the certificates fit the file, but a file it loads has
changed -- they are still tried (and checked by the kernel) the next time, and rewritten after it.

After the tree, `--deps` checks `foo.kurt` (quietly) and lists the symbols it uses from theories
that it doesn't load itself, by theory -- e.g. `` logic.kurt: `forall` `` for a file that loads
only `natural` and writes `∀` (see `load`, §8.2).

**The `.kurt` file is the only source of truth.** Everything else is derived from it, can be
deleted, and is never trusted: a `.kurtc` only holds hints, which the kernel checks each time;
the reasons Kurt prints and `cert` only show a check that already happened; and `save` writes
Kurt source again, not a snapshot of facts.

`kurt foo.kurtc` shows the certificates of `foo.kurt`, line by line, as `cert` does: the goal, the
rule (with its file and line), the values of its variables, and the facts it uses, and the
blocks it closes. Kurt checks `foo.kurt` for that (quietly, with the `.kurtc`), so what is shown
was checked by the kernel; the first line says whether the `.kurtc` still belongs to the file.


**Documents and Lean (`--latex`, `--markdown`, `--lean`, `-o`).** A checked proof as a document: `kurt --latex proof.kurt` writes `proof.tex`, `kurt --markdown
proof.kurt` writes `proof.md` -- each line in mathematical notation, indented by its block, with its
reason, and then the certificates. A line that continues a chain is written as in mathematics, its
relation and its right side (`= x`), without the left side Kurt repeats. How a symbol is written comes from its theory:

    tex alpha \alpha                    ; a symbol
    tex sum \sum_{$1=$2}^{$3} $4        ; $1, $2, ... the places of the arguments, in the order of
                                        ; the shape (`notation sum_(_,_)_`: the variable, a, b, T)

(only output: nothing Kurt checks changes; exported with `load`). The `tex` lines, and the `lean`
lines (below), belong in the theory files, with the symbols they write -- not in a file of their
own; Kurt's theories in `src/kurt/theories/` keep theirs there. Without a declaration, Greek
letters and symbols are written by their LaTeX names, longer names upright (`\mathrm{abs}`), and a
variable `$x` as `x` -- as `\mathsf{x}` only where a constant `x` is in the same formula.

A Lean 4 file of a checked proof (a prototype): `kurt --lean proof.kurt` writes `proof.lean`
(it doesn't run Lean; the last line Kurt prints is the command for that), and `lean proof.lean` checks it again
with Lean's kernel. It writes each step from its certificate -- the rule with the certificate's
values, and its premise from the cited facts -- and the theories' rules as Lean `axiom`s (but
those with a proof in Lean, see below), so Lean checks the proof, not the theories. Kurt's objects are one type `Obj`, its statements `Prop`; a
`flat` or `sym` operator comes with its associativity or commutativity as an axiom (that is what
the declaration asserts), `∀ x ∈ A P` is `∀ x, x ∈ A → P` and `∃ x ∈ A P` is `∃ x, x ∈ A ∧ P`
(§4.4's "forall-cond-def"/"exists-cond-def"), any other binder is a constant applied to `fun x =>
...` (`sum i (a, b) T` is `sum a b (fun i => T)`; logic.kurt's `∃! x P(x)` is what its definition
says, `∃ x, P x ∧ ∀ y, P y → y = x`, by its `lean`), a `def` is a Lean `def` with its defining
equation proved by `rfl` (a `def` inside a block an `obtain ⟨t, h⟩ : ∃ t, t = R := ⟨R, rfl⟩` in the
proof, local as in Kurt; a `def` over a tuple, `def coprime($a, $b) ⇔ ...`, a function of the
components, `coprime a b`; the `def`s of the symbols in what a step cites of a loaded file are Lean
`def`s too), a `case` step `rcases`, and a symbol that is applied and also an object (`f a`, `f : A →
B`) is an `Obj` applied with `k_apply`. Without a number theory, a number is a constant of its
own (`k_num_17 : Obj`, unless a theory maps the numeral, as field.kurt does: below), and a `calc` step is not translated: a `sorry`,
listed at the end of the file. The rules of propositional.kurt, logic.kurt and equality.kurt are theorems
of Lean's logic (each `lean "label" grind`, see below; `invimplies` by its `lean`), so Lean checks the
logical rules a proof uses, with or without Mathlib.

*With Mathlib (numbers).* A theory says how its symbols read in Lean (with Mathlib, but for
propositional.kurt's `lean invimplies ($2 → $1)` and logic.kurt's `∃!`), as `tex` does for LaTeX (raw to the end of the line, `$1`, `$2`, ... the places of the arguments; one template
per number of arguments, so `-` has two; only output, exported with `load`):

    lean Obj ZFSet                      ; the Lean type of Kurt's objects (set.kurt)
    lean real ℝ                          ; the Lean type of the sort `real` (number.kurt), embedded into it
    lean complex _^_ k_cpow $1 $2        ; the `complex` profile of the overloaded `^` (complex.kurt)
    lean _+_ $1 + $2                    ; an operator by its shape
    lean _-_ $1 - $2                    ; `a - b`
    lean -_ -$1                         ; `- a`
    lean -_ opaque $1                   ; `- a` has no Lean meaning here: a constant of its own
    lean _! Real.Gamma ($1 + 1)
    lean Nat member $1 ∈ Set.range (fun n : ℕ => (n : ℝ))     ; what `x ∈ Nat` means
    lean {_,...,_} k_numset (fun x_ => ∃ k_ : ℕ, x_ = $1 + k_ ∧ x_ ≤ $2)   ; a set with `...`, by its shape
    lean lim (Filter.limUnder (Filter.comap (fun x_ : ℝ => (x_ : EReal)) (nhdsWithin (($1 : EReal)) {(($1 : EReal))}ᶜ)) $2)   ; a binder: `lim v a T`

A `lean` declaration replaces the one of a file it loads (for the same number of arguments). An
overloaded operator (§5.2) is written by the least sort of each occurrence: `lean SORT OP TEMPLATE` for
the profile of that sort, else the operator's own `lean` (`+` of `ℝ` or of `ℂ`: Lean's `+` either way),
its arguments cast to the profile's type. A binder's places are its condition (if it has one) and its body, both as functions (`fun x => ...`),
and the arguments between them, a range `(a, b)` as two (`sum i (a, b) T`: `$1` a, `$2` b, `$3` the
body). `member` declares a set of numbers: a definition, the set of the embedded numbers with the
property (`k_numset`), and what membership in it means a theorem (`k_mem_Nat : ∀ x : ℝ, k_emb x ∈
Nat ↔ x ∈ Set.range ...`) -- from it the rules about the set are theorems. A set written with `...`
has the `lean` of its shape, `{_,...,_}` for `{a, ..., c}`, `{_,_,...}` for `{a, b, ...}` (the places
are its elements).

*A model of a theory's own operations.* `lean SYMBOL def TEMPLATE` makes the template a Lean
definition (`@[irreducible] noncomputable def`, named by the symbol and the number of arguments),
and the terms use its name -- they stay small, and the laws of a `flat`/`sym` operator are proved by
unfolding it. A numeral can be mapped like a symbol (`lean 0 ...`) where no theory of numbers gives
it a type. field.kurt is the example: `K` is the set of the embedded reals, and the operations decode
their arguments (`k_dec`, the inverse of `k_emb`), compute in ℝ and embed the result:

    lean K def ZFSet.range (fun x : ℝ => k_emb x)
    lean 0 k_emb (0 : ℝ)
    lean _+_ def k_emb ((k_dec $1 : ℝ) + (k_dec $2 : ℝ))

*An inductive relation.* `lean has inductive` makes the relation `has` an inductive predicate of
Lean (plain Lean, no Mathlib): its constructors are the `use`s that conclude it, one each, named
after the label (`has.variable_zero` for "variable-zero"; a premise `A ∧ B` curried), so it is the
least relation closed under them and each rule is a theorem, `lean "variable-zero" intros; apply
has.variable_zero <;> assumption`. Several such relations are one `mutual` block; a `use` with the
relation in a premise other than as an atom (`¬`, `∨`) is no constructor. lambda.kurt is the
example (typing, `↦`, `⇝`, `value`).

modal.kurt has a model of its own as the objects (`lean Obj ((Nat → Nat → Prop) → Nat → Prop)`,
Kripke semantics): `kurt --lean field.kurt` and `kurt --lean modal.kurt` prove every axiom of the
theory true in its model (doc/kurt-soundness.md §11).

*Sets and numbers.* Kurt's objects are the sets of Mathlib's model of ZFC (`ZFSet`, set.kurt's
`lean Obj ZFSet`), and a sort with a type of its own -- number.kurt's `lean real ℝ` -- is embedded
into them, as `real ⊂ set` says: `k_emb : ℝ → Obj` is a definition (an ordinal for each real, by a
well-ordering, and its von Neumann level), injective by Mathlib's theorems, so nothing is assumed.
A variable, constant or binder of the sort `real` is a real (`∀ x ∈ Nat` over `ℝ`, `x` a number by its places or `default real`),
every other object a set; a number at the place of a set is `k_emb x` (`1 ∈ A` is `k_emb 1 ∈ A`,
`{1, 2}` Lean's own `{k_emb 1, k_emb 2}`, `(1, c)` the Kuratowski pair `ZFSet.pair`), and `=`
between a number and a set compares them as sets. In set.kurt `∈` is `ZFSet`'s membership, `∅`,
`∪`, `Pow`, `×`, `map A B` (`ZFSet.funs`) Mathlib's, `{z ∈ A | P}` separation (`ZFSet.sep`; a part
chosen among the numbers, `{n ∈ Nat | n > 2}`, with the property read on the embedded numbers,
`k_lift`), a mapping applied, `f a`, the `b` with `(a, b) ∈ f` (`k_apply`, a choice), and every rule
of set.kurt, its theorems and the rules of a set by its elements (`$x ∈ {a, b, c} ≡ ...`) are
theorems of Mathlib. So a proof that mixes sets and numbers is checked against one model of both --
no axiom of set.kurt is read over the reals. The rules of propositional.kurt, logic.kurt and equality.kurt
are proved once for every type (`∀ {α : Type u}`: their variables without a sort), so "forall-elim"
applies to `∀ x ∈ Nat` over the reals and to `∀ x` over the sets alike. Without set.kurt (matrix.kurt,
lambda.kurt, a file of propositional logic) and without a model of its own (modal.kurt), the objects stay an opaque `Obj`.

The theories of numbers all read Kurt's numbers as Mathlib's reals `ℝ` (number.kurt's `lean real
ℝ`; `Real`, `Int`, `Rat` of number.kurt and natural.kurt's `Nat` extend it, as in Kurt): `Nat`, `Int`, `Rat` are the
sets of the embedded casts of `ℕ`, `ℤ`, `ℚ`, so `-` and `/` are the real ones everywhere, `^`
is the real power `Real.rpow`, and `n!` is `Γ(n + 1)` (`Real.Gamma`: `0! = 1` and `n! = n (n -
1)!` for every `n > 0`, the two rules number.kurt has, and the factorial for a natural number). In
analysis.kurt `abs` is `|x|`, `sum i (a, b) T` the sum of `T(b), T(b-1), ..., T(b - k)` for the `k + 1 =
⌊b - a⌋ + 1` terms that are at least `a`, and `0` for `a > b` (the empty sum: "sum-empty"; "sum-last" is
for `a <= b + 1`), `max`/`sup` the supremum `sSup` of the values (`min`/`inf`: `sInf`), `argmax` a
choice (Hilbert's ε), `lim` and `tends` Mathlib's limit along the punctured neighbourhoods (`lim`'s point in `EReal`, so that `lim n ∈ Nat ∞ T` is the limit along the natural numbers); in
continuity.kurt and derivative.kurt `cont`, `diff`, `deriv` are `ContinuousAt`,
`DifferentiableAt`, `deriv`; in sequences.kurt `converges` the limit along `atTop` of
the values at `0, 1, 2, ...` (`converges` in Mathlib's `EReal`: a real limit `L` is its cast `((L : ℝ) : EReal)`, ∞ and -∞ are `⊤`
and `⊥`, `ereal` is `EReal`, embedded into the sets by `k_embE` as a real by `k_emb`, ∞ and -∞ above all reals and complex numbers); in integral.kurt `integral` is Mathlib's interval integral and
`integrable` is read as "continuous on [a, b]" (the rules make a function integrable only that way).

complex.kurt reads `complex` as Mathlib's `ℂ` (`lean complex ℂ`): a real where a complex number is
required is its cast `((x : ℝ) : ℂ)`, `z + x` is the `+` of `ℂ` and `x + 1` of reals the one of `ℝ`,
`i` is `Complex.I`, `re`, `im`, `conj`, `cabs` are `Complex.re`, `Complex.im`, `starRingEnd ℂ`, `‖z‖`.
Among the sets a real is the complex number it is: `k_embC` embeds a complex number with imaginary
part 0 as its real part (`k_emb`), every other one at a von Neumann level above those of the reals
(a definition, injective, nothing assumed), and `Complex` is the set of them. The complex `^` is
`k_cpow`, the real power on two reals (`^` is one function: a real power is a complex one) and
Mathlib's `cpow` otherwise. A rule about complex numbers used for reals (`complex-div-self` for `x / x
= 1`) is a statement about their casts, which Mathlib's casts bring back (`norm_cast`, `push_cast`).

*The theories' rules are theorems.* A rule's proof in Lean is kept with the rule, in its theory:

    use $a = $b  ⇒  $a + $c = $b + $c   "add-eq"
    lean "add-eq" intros; subst_vars; rfl

`lean "label" TACTIC` is a line of a proof (a tactic, raw to the end of the line, `;` too, so no
comment after it; more lines for the same label are the next lines of the proof, an indentation
after one space is kept) of the fact "label" of the file, at its top level and after the fact --
only output, as `tex`: Kurt doesn't read the tactic. `kurt --lean` writes such a rule as a
`theorem` with this proof instead of an `axiom` (with a comment `-- number.kurt:77 "add-eq":
proved in Lean`), so Lean checks the theory's rules, not only the steps of the proof; a tactic that
doesn't prove the rule is an error in Lean. The rules a `chain` of Mathlib's relations generates
(`chain = <= <`: "chain-trans-<=/<") are theorems by `linarith`, as `flat`/`sym` of `+` are by `ring`,
and what the calculator knows of `Nat` (`6 ∈ Nat`, `k_calc_Nat`) is one of `k_mem_Nat`; a `def` of a
loaded file that a step uses is a Lean `def`, as the file's own. Every rule of the theories of
numbers (number, natural, divisibility, analysis, continuity, sequences, derivative,
integral), of complex.kurt, interval.kurt and set.kurt is proved this way -- the rules of `{a, ..., c}` and `{a, b,
...}` by the sets of their shapes' `lean`; field.kurt's and modal.kurt's in their models, lambda.kurt's as constructors -- but "integral-riemann" (true for a continuous
function, but its proof isn't in Mathlib); and the theorems Kurt proves in number.kurt, natural.kurt
and divisibility.kurt have a `lean "label"` too, for a proof that cites them (those about
`⊂`, `even`, `odd`, `divides`, `coprime` unfold the `def`s of these symbols). The tactics don't name the variables (`intros`, `‹_›`):
Kurt orders the arguments of `+`, `*` and `∧` its own way, and names its variables by numbers.
`kurt --lean number.kurt` writes a theory itself, all its rules with their proofs.

Where the proof's theories give a `lean Obj`, `kurt --lean` writes `import Mathlib`, `abbrev Obj :
Type 1 := ZFSet.{0}` with the embedding instead of the opaque `axiom Obj : Type`, a number `2` as `(2 : ℝ)`, a mapped symbol by
its template (the others stay `axiom`s), the laws of a mapped `flat`/`sym` operator as theorems
(`ring`), and a `calc` step by `norm_num` (then `simp`, `ring_nf`, `linarith`, `decide`; for a fact
that computes to the goal, the same on the fact and the goal) -- what none of them closes stays a
`sorry`, which Lean reports. The last line Kurt prints is then `lake env lean FILE`, to run in a
lake project with Mathlib. Kurt's repository has one, `scripts/lean` (Lean and Mathlib of the same
version as `scripts/lean-toolchain`; neither Kurt nor `pip install kurt-lang` needs it):

    cd scripts/lean && lake exe cache get      # once: Mathlib's prebuilt files, ~5 GB in scripts/lean/.lake
    python3 scripts/lean_check.py proof.lean   # Lean with Mathlib if the file imports it, else plain `lean`

`-o FILE` writes the document (or the Lean file) to `FILE` instead of next to the proof, `-o -` to
the standard output, for a pipe: `kurt --lean proof.kurt -o - | lean --stdin`, `kurt --markdown
proof.kurt -o - | pandoc -o proof.pdf`. Then what Kurt says goes to the standard error, and a proof
that doesn't check writes nothing (an error, exit status 1). With `-o`, one format per run
(without it, `--latex --lean` writes both files).

**An annotated file (`--annotate`).** `kurt --annotate proof.kurt` writes `proof.annotated.kurt`
(`-o FILE` elsewhere, `-o -` to the standard output, as above): the file as written, each checked
line with its reason as a comment at the column of the reasons (`-r`); for the three lines
`use A implies B`, `use A`, `B`:

    use A implies B                           ; without proof
    use A                                     ; without proof
    B                                         ; by 1(2)

Only comments are added: the lines keep their numbers, so the reasons name the lines of the file.
The declarations Kurt inferred (`const A`, `prop A 0`, `real x`, §5) are not written; Kurt infers
them again when it checks the annotated file. It is a Kurt file that checks again, with the same
result. (An annotated copy of one of Kurt's own theories is not that theory any more: its `builtin` lines
are refused, as in any file of one's own.) A line with a comment of its
own keeps it, and the reason follows it (`B   ; modus ponens ; by 5(6)`). Only the lines of the
file get a reason, not the lines Kurt derives in between (`12a`) or the results of the blocks
(`15-23 by impl-intro`); a `lean "label" TACTIC` line gets none (the tactic runs to the end of
the line). Annotating an annotated file gives the same file: a line that already ends with its
reason keeps it (a reason that changed since, after an edit, stays, and the new one follows).
A proof that doesn't check writes nothing.

## 2. Lexical structure

Kurt reads a proof one *statement* at a time; a statement occupies one or
more physical lines (see §2.1 on indentation/continuation).

- **Comments and labels** are two different things, with two syntaxes. A
  *comment* starts with `;` and runs to the end of the line; Kurt ignores
  it completely. A `;` inside a string is part of the string (`"x;y"` is a
  label), and a `lean "label" TACTIC` line has no comment (it takes the rest
  of its line raw, `;` too). A line with nothing but a comment is skipped
  like a blank line, whatever its indentation (§2.1). A *label* is a string
  written after a fact: `use A implies B "mp"`, `show A implies C "ac"`, `Q
  "derived-q"` (a bare claim), `def ... "name"`. It names the fact in Kurt's
  output (`; by mp(3)` instead of `; by 2(3)`), in error messages and in
  `--foundation`, and a label that isn't marked `local` exports the fact to
  a file that loads this one (§6.1, §6.2, §8.2). A comment never labels:
  `use A implies B ; mp` is an unlabelled fact.
- **Symbols** (identifiers) are `[A-Za-z][A-Za-z0-9]*`, optionally followed by primes (`a'`,
  `f''`) and preceded by `$`, `%` or `$$` (variables, see §3.2). A Greek letter followed by digits or
  primes is one symbol too (`λ1`, `ε'`), also as a variable (`$Γ`, `%φ`, `$Γ2`). Plain
  multi-character identifiers remain ASCII; Greek letters next to each other (`αβ`) are
  individual symbols.
- **Numbers** are `INT` (`[0-9]+`) or `FLOAT` (`[0-9]+\.[0-9]+`) literals.
- **Strings** are `"..."` (no escaping of embedded quotes); used for labels
  (`use ... "my-label"`) and for some keyword arguments that take an
  operator symbol as text (`notation _+_ 20 20`).
- **Operator characters.** Besides letters/digits, `(`, `)`, `{`, `}`, `[`,
  `]`, and `,` are always their own single-character symbols — they never
  glue to each other or to anything else, precisely so a custom `brackets`
  pair keeps working next to unrelated punctuation with no space (e.g. a
  trailing `...}` is two tokens, `...` then `}`, not one token that
  swallows the closing brace). A run of characters from `.:=+-*/#&^'∈!<>|_~`
  (note: no brackets in this class) glues together into *one* symbol
  instead (so declaring `!=` gives you a single two-character operator, but
  writing `!!` without spaces is one symbol `!!`, not two `!` tokens). One exception: `-∞` (a `-` right before `∞`) is one
  symbol, minus infinity of sequences.kurt, not `-` applied to `∞`; `- ∞` with a space is two. `∃!` and `⁻¹` are one symbol each too, and the transpose `ᵀ` (a modifier letter) is a symbol of its own: `Aᵀ` is `A` and `ᵀ`. Other characters are symbols
  one character at a time: every character of the Unicode categories `Sm` (mathematical symbols: `⋈ ⊗ ∮ ∈ ≤`),
  `So` (other symbols: arrows, `⊕ ↪ ⊢`, also emoji), `Sc` and `Sk` (currency and modifier symbols), and the letters of the blocks of
  the mathematics, the Letterlike Symbols (`ℝ ℂ ℓ`) and the Mathematical Alphanumeric Symbols (`𝒜 𝔸 𝐀`). Such a character means nothing until it is
  declared: `notation _⋈_ 50 50`, `alias`, `tex _⋈_ \bowtie` (otherwise a first use makes it a constant, as any new name). The common ones have
  a typing shortcut (§2.2: `\bowtie`, `\otimes`, `\oplus`, ...); any other is typed or pasted. **Letters of other scripts, digits, combining marks and
  invisible characters are a lexing error**: a Cyrillic `а` must not be a second `a`, so names stay ASCII and Greek. Before a line is scanned
  it is normalised to Unicode form NFC (a symbol typed as a base character and a combining mark is one character, `=` and U+0338 are `≠`);
  not NFKC, which would turn `ℝ` into `R`. A character that looks like an ASCII one, `−` (U+2212, the minus sign), `∕`, `∶`, `∗` and the fullwidth
  `＋ ＝ ＜ ＞ ｜ ～`, is a symbol of its own, and its first use as a new symbol gives a warning that says the ASCII spelling (an error with `--strict`,
  as for the notations of other languages). In a LaTeX export a symbol without a `tex` declaration is written as the character itself, which needs
  a Unicode engine (`xelatex`, `lualatex`): declare `tex`.
- **`load` (and `save`, `tex`, `lean`) are special in the lexer.** A line starting with `load` is scanned specially: everything after it up to a `;` or end
  of line is taken as a comma-separated list of filenames (quoted or bare),
  not parsed as an expression. This is why `load propositional, equality` and `load
  "my-theory.kurt"` both work, without `propositional`/`equality`/`"my-theory.kurt"`
  needing to be otherwise-valid symbols. `tex SYMBOL ...` and `lean SYMBOL ...` take the rest of
  the line raw, as LaTeX or Lean text (§1, documents and Lean), up to a comment; `lean "label"
  ...` (a line of a proof in Lean) takes all of it, `;` too -- such a line has no comment.

### 2.1 Statements, indentation, and line continuation

A statement can span more than one physical line: if a line ends
mid-expression, Kurt automatically treats the next line as its
continuation — no explicit continuation marker is needed.

In a *file*, indentation is significant, and the same in the shell (§9).
The rule:

- **The indentation of a line** is the number of its leading spaces. A
  tab moves to the next multiple of four (a tab stop every four columns,
  Python's `expandtabs(4)`): `⇥` and `␣␣⇥` are both 4, `␣␣␣␣⇥` and `⇥⇥` both
  8. There is no option or environment variable for this, and none for the
  width of a block; `-r N` (§1) sets only the column of the reasons in
  Kurt's *output*.
- **A block** opens with `proof`, `assume`, `case`, `let`, `pick`,
  `sandbox` or `expect` (§7, §9): the next line must be indented more than
  the opening line -- by any number of spaces (2, 4, 7, ...; Kurt's own
  output and the shell use 4) -- and that indentation is the block's: every
  further line of the block has exactly it. A line indented less closes
  blocks until its indentation is that of an enclosing block, and it must
  hit one exactly ("does not match any previous block"). A line indented
  more without a block opening before it is an error ("unexpected
  increased indentation"), except for the continuation lines of a chain
  (§4.6).
- **A blank line**, or a line with nothing but a **comment**, is always
  safe anywhere, at any indentation, including deep inside a nested block:
  it's skipped outright rather than measured, so it never closes a block
  on its own. A **comment at the end of a line** (`assume A ; the
  premise`, `qed ; done`) changes nothing either.
- **A statement continued** over several lines (a line that ends inside
  brackets or after an operator, `use (A implies` then `B)`) is read as
  one: the indentation of its continuation lines doesn't matter, and a
  blank or comment line inside it is skipped.

(proofs/debug/indentation-widths-and-tabs.kurt; the errors in
proofs/errors/layout.kurt.)

### 2.2 LaTeX-style input shortcuts (interactive shell only)

Typing Unicode symbols is inconvenient on most keyboards, so **in the
interactive shell**, before a line is scanned, Kurt rewrites LaTeX-style
commands to their Unicode equivalent: `\forall` → `∀`, `\exists` → `∃`,
`\implies` → `⇒`, `\invimplies` → `⇐`, `\and`/`\or`/`\not` (or `\neg`)/`\iff`/`\equiv`/
`\top`/`\bottom` → `∧`/`∨`/`¬`/`⇔`/`≡`/`⊤`/`⊥`, `\in`/`\notin`/`\ni`/`\subset`/`\subseteq`/
`\supset`/`\supseteq`/`\cup`/`\cap`/`\setminus`/`\complement`/`\emptyset`/`\to`/`\mapsto`/`\leadsto`/`\circ`,
`\times`/`\cdot`/`\langle`/`\rangle`/`\perp`/`\infty`, `\leq`/`\geq`/`\neq`, `\sim`/`\approx`/`\prec`/`\preceq`,
`\inv` → `⁻¹`, `\T` → `ᵀ` (the transpose), `\N`/`\Z`/`\Q`/`\R`/`\C` → `ℕ`/`ℤ`/`ℚ`/`ℝ`/`ℂ`,
`\box`/`\b`/`\diamond`/`\d` (modal logic), `\vdash` → `⊢`, `\star` → `⋆` (group.kurt), the other symbols of §2 (`\bowtie`, `\otimes`, `\oplus`, ...), and the full Greek alphabet
(`\alpha`, `\Gamma`, ...). The standard LaTeX names work too: `\le`/`\ge`/`\ne`,
`\lnot`, `\land`/`\wedge`, `\lor`/`\vee`, `\Rightarrow`, `\Leftrightarrow`, `\bot`. **This replacement only happens for lines typed
at the interactive prompt — it is not applied when reading a `.kurt` file.**
A saved proof file must already contain the real Unicode characters, or the ASCII words: every
symbol of Kurt's theories has one (`union` for `∪`, §4.7), and a file's own symbol gets one with
`alias`.

## 3. Terms, symbols, and their roles

Every parsed term (`Expr` internally) is either a single symbol/number/
string (a leaf) or an operator applied to one or more sub-terms. There is no
separate "statement" syntax — a term *is* a formula once it's been checked
to be a statement (§5).

### 3.1 Function application is just an infix operator

Space is a built-in infix operator (declared in the hard-coded
`minimal.kurt`, see §8.1), so `f x` means "`f` applied to `x`". A symbol
without an `arity` is curried: `f x y` is one call, `(f x y)` (so `f x` is no
subterm of it that a rule could rewrite). `(f x) y` is another term, `f x` applied to
`y`, and so is `f(x)(y)`: glued brackets are read left to right, `F(h)(a)` is `(F(h))(a)`, a
functional applied to a function, then to a point (a glued bracket after a space still binds first:
`inv det(A)` is `inv (det(A))`). So a rule about `$g($x)` takes `f(x)` for `$g` in `f(x)(y)`. With a declared `arity` (§4.3), `f`
takes exactly that many arguments, and further ones apply to the result: with
`arity f 2`, `f x y z` is `(f x y) z`, and `(f x) y` is an error, `f x` lacks an
argument -- a forgotten argument or a misplaced bracket is caught. `f(x, y)` is
something else: `f` applied to one argument, the pair `(x, y)` (§4.3). Where a
function is applied in steps as a term of its own, as in the lambda calculus, a
theory writes application as an operator (lambda.kurt). This is also why you can write `not A` even though `not` is
declared as a `prefix` operator elsewhere — a bare `symbol symbol`
juxtaposition is space-application regardless.

Function application binds more tightly than every other operator, as in
mathematics: `f x + y` and `f(x) + y` are `(f x) + y`, and `s n in Nat` is
`(s n) in Nat`. Parentheses only group, so `f(x)` is just `f x` -- with one
difference: a bracket written directly after a symbol, without a space, makes
one term that binds more tightly still. So `inv det(A)` is `inv (det A)` (while
`inv det (A)` is `inv det A`, `inv` with the two arguments `det` and `A`), and in the
condition of a binder,
`∀ $x ∈ Perp(M) Q($x)` reads `Perp(M)` as one term. Glued brackets one after the other are read left to
right: `f(a)(b)` is `(f(a))(b)`, as for a mapping that returns a mapping (§3.1). `f(a, b)` is `f` applied to the pair `(a, b)` (a mapping on `A × B`),
while `f a b` is a symbol with two arguments (`arity f 2`).

### 3.2 Constants vs. variables

Every symbol in a formula is exactly one of (before its first use, a symbol with only a shape
or type declaration, `infix`, `arity`, `prop`, is neither yet, §3.4):

- a **constant** — one fixed, specific object, declared with `const x`, or
  implicitly whenever it's introduced by `let`/`pick`/`def`/`brackets`, or
  the first time a symbol that isn't a variable (no sigil, no `var`) is used in a formula (e.g.
  after `use P c`, both `P` and `c` are constants; `prop` only records
  the statement places of a symbol, see §5, not whether it is a constant). Such a
  first use is shown as an ordinary declaration in the output (`const P ;
  added constant`), including when the symbol already had a syntax or
  type declaration such as `infix P ...` or `prop P`. A wholly undeclared
  symbol is often a typo; with `--strict` (§1), it is an error instead. For the usual slips -- a notation of another language
  (`!=`, `->`, `<=>`, `:=`, `by`) or a symbol that a theory of Kurt declares (`≤`: `load number`) -- a warning at the line says the
  Kurt spelling or the theory (with `--strict` it is part of the error). Or
- a **variable** — may stand for arbitrary objects, declared with `var x`.

Once a symbol's role is fixed *on a given level* (see §9 on blocks/levels),
it cannot be changed in either direction on that level: declaring `const x`
then `var x` fails, and so does the reverse. A symbol that is a constant
inside a block can still be an ordinary (as-yet-undecided) symbol outside
it, once the block closes and its constants go out of scope.

**A `var` needs no `let` in a proof.** A `show` about declared variables is a claim for all of
them, and its proof works with them as they are: no `let x, y` first (that is for a `const`-like
fresh object, §9.2). After `var x, y`, `show x > y implies not x = y` is proved by `assume x > y`,
`assume x = y`, ... directly (regression test: `proofs/debug/var-needs-no-let.kurt`).

**A sort with the names.** `var real x, y, z` declares the variables `x`, `y`, `z` and gives them the sort `real`: it is
`var x, y, z` followed by `real x, y, z` (§5.2); `const real c, d` is `const c, d` and `real c, d` the same way. Only the plain
form: a sort in front of the list, no places (`real x 0` is the sort line of §5.2 itself).

**How Kurt handles variables:**

- A variable stands for anything: a `use`, `def` or `todo` with a variable
  in it is a *schema*, which the search instantiates by matching -- `use $a
  = $a` gives `c = c` for every term `c`. A variable is written with a sigil,
  `$x` for a term and `%A` for a formula -- or as a plain name declared with
  `var x`, which is the same thing in nicer clothes: the theories write `var
  n, m` and then `use n + 0 = n`, as a textbook would. Kurt shows the schema
  it reads from such names (`var x`, then `use ∃ z (R z x)` gives `; schema: ∃ z (R z $x)`), and warns when a `use` only relates
  declared variables (`use a <= b` with `var a, b` says every number is
  below every number).
- A constant stands for one object. `const c` declares it; `let x`, `pick c`
  and `def` introduce one; so does the first use of an undeclared name.
- Inside a block, a variable can be held fixed: `let x` (a new name, or a
  declared `var x`; `let $x` is a type error, a `$` name is always a variable) makes it an arbitrary but fixed object for the block,
  and closing the block gives the `∀` (§9.2); an assumption's variables are
  fixed inside it the same way (`assume P $x`: one `$x` throughout the block).
- `load` exports no variable: a loaded file's `var n` stays its own, and its
  schemas arrive with internal variables (`$$07`), so the loader's `n` is
  free for anything. A declared `var` of the loader can't be a constant of a
  loaded file, or the other way round (§7 of doc/kurt-soundness.md).
- Variables are never a value of each other's binders: a `$T` under a binder
  over `$i` stands for a term that doesn't depend on `$i`, unless the rule
  only ever uses it under that binder or with a substitution for `$i`
  (`sum $i ($a, $b) $T`; doc/kurt-soundness.md §8.10).

The alternative -- variables only with a sigil, no `var` -- was weighed and
rejected: it would make the theories and the proofs uglier for a tidiness
that the warning and the `; schema:` output already give.

**The sigils, in one place.** A variable written with a sigil is a variable by its name alone,
everywhere, without a declaration:

| sigil | the variable | example |
|---|---|---|
| `$x` | a term variable: stands for any term (an object) of its sort | `use $a = $a` |
| `%A` | a statement variable: stands for any statement | `use %A and %B implies %A` |
| `$$x` | a polymorphic (polysorted) term variable: the bound variable of a rule for a binder over any sort (§5.2) | logic.kurt's `∀ $$x %A ⇒ sub $$x $a %A` |

There are two kinds, `$` and `%`, because a statement is not an object (§5.1): a term and a statement are never a value of the same variable, so the sigil
says which a variable stands for. `$$` is a `$` that isn't tied to one sort.

*A sigil and the sorts* (§5.2). A term variable has a sort like every symbol: `$x` ranges over the
objects of its sort and of the smaller sorts, and the sigil doesn't say which. The sort comes from
a declaration (`real $x` or `var real x`, `set $A`), from a place of an operator where it is used
(`$x + 1` is a number, `$x ∈ $A` takes an element of any sort on the left, a set on the right) or
from `default real` of the file; without any of them it is `any`, the sort of all objects, so
`$x` is any object. A statement variable `%A` has no sort: it is not an object. `$$x` is the one
exception, a variable that has no sort of its own: a rule with a binder `∀ $$x ...` is
*polymorphic* (polysorted): each use of the rule takes the sort of the binder it is matched with
(`∀ n (...)` over the numbers, `∀ A (...)` over the sets), once per use (the rule can't mix two
sorts). Because of that, `$$x` may occur only in its binder, in `sub`s and as a side of `=`. There is no other
sigil: `@x` is a scanning error. A plain name declared with `var` is a variable too (a term
variable, or a statement variable with `prop`, §5.1).

Symbols starting with `$` or `%` are **always** variables: `const $x` is an
error ("symbol `$x` starts with `$`, so it is always a variable and can not
be declared a constant"); `var $x` is accepted and changes nothing, and a
`$x` never becomes a constant by its first use. They exist specifically to write *axiom schemas* in `use` lines,
where `$x` stands for an arbitrary term (e.g. `use $a = $a`)
and `%A` stands for an arbitrary statement (e.g. `use %A and %B
implies %A`); mixing them up is a type error (`$A implies $A`), and no
step gives a `$`-variable a formula or a `%`-variable a term as its value
(the search refuses it, the kernel checks it again). `let` fixes a term
only (`let %A` is a type error): a statement variable needs
no `let`, in a proof it stays the same statement, and an `assume` holds it
fixed in its block (§5.1). You'll see `$`-variables and `%`-variables throughout every
`.kurt` theory file under `src/kurt/theories/`.

### 3.3 What "new" means

Because there's no separate declaration step for most symbols, `const`/
`var`/`prop` mostly exist to be explicit, to catch typos (redeclaring the
same symbol raises an error -- a repeated `var x` is accepted and changes nothing), and to control what "new" means for keywords
that require a genuinely fresh symbol (`def`, `let`, `pick`, `brackets`).

### 3.4 Who declares what: the rules in one place

Most symbols are declared by using them. What each kind of line does to a symbol:

| line | the symbol is then |
|---|---|
| `$x`, `%A`, `$$x` anywhere | a variable, by its name alone: `$x` for a term, `%A` for a formula, `$$x` for a term of any sort (needs no declaration, never a constant) |
| `var x` | a variable (also an operator: `notation _⋆_ 50 50` and then `var ⋆`, or `var _⋆_` by its shape, which a token of two shapes needs; a function symbol: `arity ι 1`, `var ι`; §5.4) |
| `const x` | a constant |
| `notation ⟨_⟩` | both brackets constants |
| `def g = ...` | `g` a new constant (a new symbol on the right side is introduced as on any line) |
| `let x`, `pick x` | a constant inside the block (one arbitrary object); after the block, `x` is free again. `x` is a new name or a declared `var x`; an existing constant, a name fixed by an enclosing `assume`, and a `$`/`%` name are errors |
| `assume P $x` | `$x` fixed inside the block (not a variable there) |
| `arity`, `infix`, `prefix`, `postfix`, `prop`, and a declared sort such as `nat` | declared, but neither constant nor variable: these give shape or type information only |
| `sort nat` | `nat` a reserved sort name and declaration keyword, never a term symbol |
| `binder`, `flat`, `sym` | a constant: each gives the named operator fixed semantic behavior |
| `chain OP...` | every named relation a constant with a statement as its result (`prop OP 0`), because `chain` adds fixed transitivity rules |
| `builtin x operation` | `x` a constant with the fixed calculator meaning (a bracket binding applies to the bracket expression); with a role of the engine (`builtin _iff_ equivalence`; an operator by its shape), `x` keeps what it is |
| `alias new old` | `new` another spelling of `old`, including `old`'s constant/variable role and properties |
| the first use in a formula of a symbol that isn't a variable | a constant, reported as `const SYMBOL ; added constant` |

Further rules:
- **The prop signature comes from the first use** (§5), unless declared with `prop`: a symbol
  at a statement place is a statement (`use P a` makes `P` one, `a` not), an operator whose
  arguments are statements gets these places. Each inferred signature is reported as a valid
  declaration, for example `prop P 0 ; added statement places`, before the line that uses the
  symbol first: written there in the file, these lines declare the same.
- **Declare before the first use.** After it, `const`, `var`, `prop`, a user sort, `arity`, `infix`,
  `prefix`, `postfix` for that symbol are errors ("already used in a formula"): the formula was
  read with what was known then.
- **Syntax and meaning are separate.** Fixity, arity, `prop`, and optional sorts say how a symbol is parsed and
  typed; they deliberately do not decide whether it is a constant or a variable. `binder`,
  `flat`, `sym`, `chain` and calculator bindings do decide: their behavior belongs to one fixed
  operator, so Kurt makes it a constant and prints the implied declaration. A variable operator
  may still have fixity, arity and a prop signature, as `group.kurt`'s schematic `⋆` does.
- **The variable of a binder.** Without a condition, `∀ x (...)` binds `x` (a new name or a
  variable; it doesn't become a constant). The bound variable is written as a plain name, `∀ x (x = x)`,
  `∃ x > 0 P(x)`: it needs no declaration and no sigil, and a `$` on it (`∀ $x ($x = $x)`) is accepted but
  not needed. The sigils `$` and `%` are for the *free* variables of a rule (`use $a + 0 = $a`,
  `use %A ⇒ %A`), where they say "for any term" or "for any statement"; a free plain name is a constant. With a condition, it binds the first symbol of the
  condition, as written, that is new or a variable and not bound by an enclosing binder:
  `x` in `∀ x > 0 (...)`, `x` in `∀ c < x (...)` with a constant `c`, `$x` in `∀ (P $x) (...)`
  with a predicate `P`, `x` in `∀ (0 < e) (∀ (e < x) ...)`. Kurt decides it when it reads the
  line and stores it with the condition (§4.4), so the binder binds the same variable for the
  rest of the file -- also when a block closes and its constants are free again. A condition
  without such a symbol is an error ("has no variable to bind").
- **`load`** brings the symbols that the exported facts need and the ones the file declares at
  its top level without `local` (§8.2), with their declarations.
- **`--strict`** (§1) keeps all these rules but one: the first use of a symbol that wasn't
  declared at all (neither by a line of the table nor by an earlier use) is an error, not a new
  constant. A declaration like `prop Q` or `notation _⋆_ 50 50` counts. (It also refuses `use`,
  `todo`, `flat`, `sym` and `builtin` outside the trusted theories, and a `chain` there needs its rules proved, §4.6.)

**Variables, constants and binders in one place** (the four rules):

1. **A variable is ad hoc or declared.** `$x` (a term), `%A` (a statement) and `$$x` are variables by
   their name and need no declaration; a plain name is a variable after `var x`. A plain name that
   is neither declared nor a variable is a constant from its first use on a formula.
2. **`let` and `pick` introduce a constant, and take only a new symbol.** The name is new (never
   used as a constant) or a declared `var x`, which becomes a constant of the block. They refuse an
   existing constant ("already a constant and can not be declared freshly again"), a name that an
   enclosing `assume` fixed, and an ad hoc variable: `let $x`, `let %A` and `pick $x with ...` are type
   errors, because a `$` or `%` name is always a variable (as `const $x` is an error). A claim with free
   `$`-variables needs no `let`: they are one arbitrary object in its proof, and so is a `var`.
   `pick` works the same as `let`, and `pick x, y, z with F` picks several witnesses (§9.3).
3. **A binder binds a variable or a new symbol, never a constant.** `∀ x`, `sum i`, `lim v` bind a
   plain name that is new (it needs no declaration and stays undeclared), a declared `var`, or a
   `$x`; a constant is refused ("first arg of binding operator must not be constant ... give the bound
   variable another name"). Names fixed by an enclosing block (`let`, `pick`, `assume`) count as constants there.
4. **`sub $x $a A` is a binder over `$x` with two extra rules**: its first argument must be a
   variable (`$x` or a declared `var x`), not a new symbol; it is written only in `use` and `def`
   (in a claim, write the result of the substitution); and it is never nested.

`tutorial/20-constants-variables-and-declarations.kurt` shows these rules, one at a time.

## 4. Building the grammar

Kurt's grammar is not fixed. Kurt reads with a Pratt (TDOP) parser whose table is filled from declarations in Kurt
source; only grouping `( )`, the comma `"_,_" 5 4` and application, the space `"_ _" 90 90`, are declared by the
core (minimal.kurt). The declarations fall into four groups:

| group | keywords | examples |
|---|---|---|
| how a symbol is **written** | `notation` (§4.1-§4.3); its short forms `infix`, `prefix`, `postfix`, `brackets`, `arity` | `notation _+_ 60 60`, `notation -_ 72`, `notation {_}`, `notation _:_→_ 25 25`, `notation f__`, `notation g(_,_)`, `notation sum_(_,_)_ 65` |
| what it **means** | `binder`, `nested` (§4.4), `flat`, `sym` (§4.5), `chain` (§4.6), `alias` (§4.7), `const`, `var`, `prop`, the sorts (§5), `builtin` (§10) | `binder sum`, `nested forall`, `flat +`, `chain = <= <`, `alias ⇒ implies`, `prop _<_ 0`, `real _+_ 0 1 2`, `builtin _iff_ equivalence` |
| how it is **read and translated** | `inline` (§6.2), `tex`, `lean` (§1) | `inline $a > $b iff $b < $a`, `tex _/_ \frac{$1}{$2}`, `lean _+_ $1 + $2` |
| **asking** what is declared | a keyword alone, `syntax`, `theory`, `info`, `help`, `parse`, `tokenize` (§4.8, §4.9) | `notation`, `syntax -`, `syntax _-_`, `theory sum`, `info four`, `help binder` |

Three rules hold throughout:

- **A shape is written without spaces**, with a `_` for each argument and a binding power for each hole at an end
  of it: `_+_` takes two, `-_` one, `{_}` none. A function symbol is declared by its arguments, `f__` (`f a b`) or
  `g(_,_)` (`g(a, b)`, one argument, a pair); its last argument may get a power, which only a binder reads.
- **The short forms take the token only**: `infix + 60 60` is `notation _+_ 60 60`, `arity f 2` is `notation f__`.
  The theories write `notation` for every symbol, function symbols too (`notation Icc__`, `notation iota_`); the short forms
  stay for a file of one's own.
- **A declaration about a symbol names it by its shape**, as declared (`prop _<_ 0`, `builtin -_ negate`,
  `tex g(_,_) ...`), since a token alone may be two operators (`_-_` and `-_`). `flat`, `sym`, `chain`, `binder`,
  `var` and `const` take the token too (`flat +`, `binder sum`, `var ⋆`, `const f`), where it can only mean one
  symbol. For `var` and `const` a token of two shapes is an error that names them: `var -_`, `var _-_` or both. Kurt prints `var`
  and `const` lines by the shape: `var ⋆` after `notation _⋆_ 70 70` is shown as `var _⋆_`, `const f` after `arity f 2` as `const f__`.

`notation` says how a symbol is written, the other keywords what it means: so the power of a binder's body is a part
of its notation (`notation forall__ 17`), and `binder forall` adds only the binding.

### 4.1 `notation`

    notation _OP_ lbp rbp     ; infix, e.g. notation _+_ 60 60:        a + b
    notation OP_ rbp          ; prefix, e.g. notation -_ 72:           - a
    notation _OP lbp          ; postfix, e.g. notation _! 82:          n !
    notation L_R              ; brackets, e.g. notation ⟨_⟩:           ⟨a, b⟩ (§4.2)
    notation SHAPE [L] [R]    ; mixfix, e.g. notation _:_→_ 25 25:     f : A → B (set.kurt)
    notation f__              ; a function symbol, the same as `arity f 2` (§4.3)
    notation g(_,_)          ; a function symbol of one argument, a pair (§4.3)

    infix OP lbp rbp          ; the same as notation _OP_ lbp rbp (sugar, the token only)
    prefix OP rbp             ; the same as notation OP_ rbp
    postfix OP lbp            ; the same as notation _OP lbp
    brackets L R              ; the same as notation L_R

An operator is declared by its *shape*: the operator with a `_` for each argument, written without spaces. The shape
says where the arguments go, and the numbers after it are its binding powers, **one for each hole at an end** of the
shape: two for an infix operator, one for a prefix or postfix one, none for brackets (whose hole is between two
tokens). A token that can't be written bare is written in a string, as minimal.kurt does for the comma and the
space: `notation "_,_" 5 4`, `notation "_ _" 90 90`. A comma-separated list declares several shapes in one line,
`notation _+_ 60 60, _-_ 60 60`. Examples from the theories:

    notation _implies_ 13 12      ; minimal.kurt: right associative (13 > 12), `A ⇒ B ⇒ C` is `A ⇒ (B ⇒ C)`
    notation _and_ 16 16          ; minimal.kurt: left associative (equal powers)
    notation not_ 18              ; propositional.kurt: a prefix operator
    notation _^_ 75 74            ; number.kurt: `2 ^ 3 ^ 2` is `2 ^ 9`
    notation _! 82                ; number.kurt: the factorial
    notation {_}                  ; set.kurt: the curly brackets of `{a, b}`
    notation _:_→_ 25 25          ; set.kurt: `f : A → B`, a mixfix shape

Binding powers control precedence and associativity: for an infix shape, `lbp > rbp` makes the operator *right*
associative, `lbp == rbp` left associative (`a - b - c` is `(a - b) - c`), and a `flat` operator (§4.5) collects all
its arguments anyway. The same token may have a prefix and an infix shape, `-_` and `_-_`: two symbols, the inverse and
subtraction, each with its own laws. Other shapes of one token are an error, `_!` next to `_!_` (after `n !`, the
parser could not tell whether an argument follows). Fixity alone does not classify a symbol as constant or variable.

**A file declares shapes, not tokens.** Two theories may share a token by different shapes: lambda.kurt's `M : A`
is the shape `_:_`, set.kurt's `f : A → B` the shape `_:_→_`, and the two are loaded together (§8.2).

**A declaration about an operator names its shape.** `lean`, `tex`, `prop`, `builtin` and the sort lines name an
operator by its shape, `lean _+_ $1 + $2`, `tex _/_ \frac{$1}{$2}`, `prop _<_ 0`, `builtin -_ negate`,
`real _+_ 0 1 2`: the token alone may be two operators (`-` is `_-_` and `-_`), and the token alone is an error that
says the shape. A function symbol is named by its shape too, `tex f_ f($1)`, `prop even_ 0` (`tex f f($1)` is an error
that says `f_`), and one with a shape of its arguments as it is declared, `tex g(_,_) g($1)`, `lean sum_(_,_)_ ...`
(`g_` is an error that says `g(_,_)`); a name without arguments stays a name (`tex alpha \alpha`), a bracket pair is
named by its left bracket. `flat`,
`sym` and `chain` take an infix operator by its token or its shape (`flat +`, `flat _+_`), since there it can only
mean the infix one.

**Mixfix: a symbol around its arguments.** A shape with at least two fixed tokens declares a symbol that is written
around its arguments: `notation _:_→_ 25 25` (set.kurt), `notation if_then_else_ 5`. Its term is the shape applied to
the arguments, `f : A → B` is the term `_:_→_` of `f`, `A` and `B`. The first fixed token starts it: after a hole it
is read like an infix operator, with the left power `L`, else like a prefix one. A hole between two fixed tokens is
read up to the next one, as inside brackets, and a hole at the end with the right power `R`. The next fixed token
ends a hole at its own depth only (a stack of expected tokens): inside round brackets it is read as what else it is, an
operator by an `alias` (`alias | divides` beside set.kurt's `{_|_}`). The later fixed tokens
are new symbols and no symbols of their own: `A → B` alone is an error that says the shape. A shape may start with a
left bracket and end with its right one, `notation {_}, {_|_}`: it is read with the brackets, part by part (after
`{`, a `}` ends `{}`, else a hole starts, which `}` or `|` ends). set.kurt reads
`f : A → B` as `f ∈ map A B` with an `inline` (§6.2), and `to` is the ASCII name of its `→` (`f : A to B`). In an
editor (`kurt --lsp`), the hover on a fixed token says the shape, where it is declared and, with an `inline`, how it
is read (`f ∈ (map A B)`).

**The sugar.** `infix + 60 60`, `prefix - 72`, `postfix ! 82` and `brackets [ ]` are the same as `notation _+_ 60 60`,
`notation -_ 72`, `notation _! 82` and `notation [_]`: they take the token only (`infix _-_ 90 90` is an error, the
shape goes with `notation`). There is no `mixfix` keyword: a mixfix shape needs more than a token, `notation _:_→_ 25 25`.

**Listing the notations.** `notation` alone lists every declared notation, and `infix`, `prefix`, `postfix` and
`brackets` alone list those of one kind, `arity` alone the function symbols declared by their number of arguments (not
`g(_,_)`), each line as it would be declared (`notation _+_ 60 60`), across all open levels; `syntax :` or `syntax →` finds a mixfix declaration by one of its fixed tokens. The other
property keywords (`const`, `var`, `sort`, `prop`, `binder`, `nested`, `chain`, `flat`, `sym`, and
`alias`) list the same way; `builtin` alone lists the roles and calculator bindings (without locations), and
`default` alone the file's default sort (`; no default sort`). Every listed entry's comment gives both its scope
level and the source location that established that exact property, for example `; level 1, natural.kurt:20`. A
basename is shown normally; if two loaded files have the same basename, Kurt shows their paths to keep the locations
unambiguous. Hard-coded core declarations have no source line and therefore show only their level.

### 4.2 Brackets

    notation L_R            ; e.g. notation ⟨_⟩, notation [_]

A shape of two tokens around one hole, without powers, declares a new matching pair of bracket symbols. **Only
Kurt's own `(` `)` pair (declared exactly this way in `minimal.kurt`, `notation (_)`) is treated as pure,
disappearing grouping** — `(A)` really is just `A`. Any *other* bracket pair you declare yourself stays around as a
genuine operator: `[A]` parses to a real term whose operator is an internal name combining `[` and `]` (rendered as
`[]` if you `parse`/`format sexpr` it), not to `A`. Inside brackets, `a, b` is a list: `⟨a, b⟩` for a scalar product
(`notation ⟨_⟩`; in the shell `\langle`, `\rangle`). Custom brackets are meant to carry their own meaning via
`arity`/`prop`/`use` axioms about the resulting operator, not as alternative parentheses. The two delimiter symbols
become constants. A later `prop LEFT ...` or `builtin LEFT ...` declaration applies to the combined bracket
expression, and listings print the declaration, `notation ⟨_⟩`.

### 4.3 `arity`

    arity SYMBOL N         ; e.g. arity f 2:         f a b      (the same as `notation f__`)
    notation SYMBOL SHAPE  ; e.g. notation g(_,_):  g(a, b), one argument, a pair
                           ;      notation sum_(_,_)_:  sum i (0, n) f

Declares that `SYMBOL` is a plain (non-infix/prefix/postfix) function or
predicate symbol taking exactly `N` arguments by space-application: `f a b`
parses as one call `(f a b)` (`arity f__ 2` is an error: `arity` takes the name). The shape of the arguments says
more; it is a `notation` (`arity g (_,_)` is an error that says `notation g(_,_)`), written as the symbol is
used: `_` for an argument, `(_,_)` for a tuple of two (also nested, `((_,_),
_)`); Kurt checks each use, so `g(a)` or `g(a, b, c)` with `notation g(_,_)` is
an error ("`g` takes `g(_,_)`"), and a variable may stand for a tuple
(`g($p)`). `notation g(_)` is an error that says `notation g_`: a tuple has at least two elements. A symbol with no declared arity is *unchecked* (its arity is 0): it takes all
the arguments that follow it, curried, and nothing checks them (§3.1). You
cannot set an `arity` on a symbol that's already an operator (infix, prefix, postfix)
or a bracket (their arities — 2, 1, 1 — are implicit and fixed), and you
cannot re-set an arity once declared.

**A convention of the theories** (not a rule of the language): a function of numbers takes its arguments one after the other,
`Icc a b`, `lim v a T` (`notation Icc__`); a structure or a relation between objects takes a tuple,
`coprime(a, b)`, `group(G, _⋆_, e, ι_)`, `hassize(A, n)`, `injective(f, A)` (`notation coprime(_,_)`). A theory's arity is fixed by that theory --
a file that loads it can not declare another -- so a use in the other form is an error that says the right form
(`write coprime(a, b)`, `write Icc a b`).

Round brackets group, so `f(x)` is `f x`, `((a))` is `a`, and `f(x) = x * x`
reads as usual. Round brackets around a list are a tuple, a term of its own:
`(a, b)` is a pair, `(a, b, c)` a triple, and `(a, (b, c))` a pair
whose second component is a pair -- so `g(a, b)` is `g` applied to one
argument, the pair, never `g a b`.
`a, b, c` without round brackets is a list: the elements in `{a, b}` or
`⟨a, b⟩`, or the formulas of `use A, B`; `{(a, b)}` is the set with one
element, the pair. Binders (`sum`, `∀`, ...) take their arguments as written,
e.g. `sum i (0, n) f` with the pair `(0, n)`.

`def` defines a function of a tuple by its components, `def f($x, $y) = ...`:
tuples are free, two are equal only if their components are, so this is
conservative (doc/kurt-soundness.md §8.14).

**An operator with its holes:** `_+_` (infix), `-_` (prefix, also `not_`) and `_!` (postfix) write the operator with
a `_` for each argument, also `_∧_` and `_implies_`. Alone it is the operator itself, as the argument of an operator
parameter, `group(G, _⋆_, e, ι_)`, `group(R, _+_, 0, -_)`, and it says its shape: the `-` of `-_` is the prefix one,
that of `_-_` the infix one. A function symbol is passed with its holes too, as `const` prints it: `inv_` for
`arity inv 1`, `g__` for `arity g 2` (its arity must be declared before); its bare name there, `group(R, _+_, 0, inv)`,
is a type error that says to write `inv_`, and `g_` for `g` of two arguments a parse error that says `g__`. It is also
the one argument of a function symbol: `zeroprop P_` and `zeroprop(P_)` pass `P` (`def zeroprop P_ iff P 0`). A
function symbol as an argument is printed with its holes, `zeroprop ev_`. An operator is not an object (§5.3): elsewhere, `_+_` or a bare `f` is a type error. A shape names an operator, in a
declaration or as the argument of a parameter; it is not applied: `_+_(a, b)`, `_+_ a b`, `-_(a)`, `not_(P)` and `g_(a)`
are a type error that says to write the arguments in the holes, `a + b`, `- a`, `not P`, `g(a)`. The shape must be declared: `_not_` is an error
(`not` is prefix: write `not_`), and an operator that no loaded theory declares is no operator (`_<+>_`: a ParseError that says to `load` its theory or declare it). Only the written form is new, the stored term is
the same, and the symbol keeps its name `+`; an `_` in other places (`notation g(_,_)`) is what it was. An operator can also be a variable -- `var ⋆` and
`notation _⋆_ 70 70` -- then `$a ⋆ $b` in a rule matches `x + y` as well as `a ⋆ b`
(by the rules of the operator it stands for, e.g. `flat`, `sym`). See
§5.4 and `group.kurt`.

The operator alone in round brackets, `(⋆)`, `(+)`, is an error (it does not say the shape:
`(-)`, the inverse or subtraction?); the message says the form with holes. Kurt prints an operator in its hole form,
in the shape it was written in.

A relation as a parameter works the same way: a variable with a statement as its result,
`var R` and `prop R 0`, then `R(x, y)` -- or with `notation _R_ 20 20` also `x R y`,
which matches `x < y` or `x ∈ y` -- e.g. `def reflexive(_R_, $A) ⇔ ∀ x ∈ $A (x
R x)`, and then `reflexive(_<=_, A)`. (`$R(x, y)` is a term, not a formula: a
`$` variable stands for a term.) The symbols `~`, `∼` (`\sim`), `≈`
(`\approx`), `≺` (`\prec`), `≼` (`\preceq`) are free for relations of your own.
Names may end in primes, `a'`, `f''`, and a Greek letter may have digits, `λ1`.

Empty brackets (`()`, `{}`, ...) are allowed and parse to nothing; the only
place this is meaningful is directly after an arity-0 symbol, where `f()`
then parses to *exactly* `f` — the same expression as writing `f` alone,
matching ordinary mathematical usage of `()` for "no arguments." Directly
after a symbol with a declared arity of 1 or more, `f()` is instead a
clear, specific `EvalError` ("empty brackets `()` cannot supply an
argument for `f`, which needs N argument(s)"), not a confusing parse —
empty parens can never actually supply a real argument. With set.kurt, `{}` alone is the empty set, `∅` (§4.7).

### 4.4 `binder`

    binder SYMBOL            ; e.g. binder sum, after notation sum_(_,_)_ 65: the power of the body is a part of the notation
    nested SYMBOL, ...       ; e.g. nested forall, exists: the variable may be a list (below)

Declares `SYMBOL` a *variable-binding operator*: its first argument is
treated as a bound variable (or, with the sugar below, a condition, a statement
whose free variable is the one being bound) for the rest of the
expression. `forall`/`exists` are declared exactly this way, in
`logic.kurt` (`notation forall__ 17, exists__ 17`, `binder forall, exists`), together
with their roles (`builtin forall universal, ...`, §8.1) and their axioms
(`forall-elim`, `exists-intro`).
For a plain space-applied binder, the symbol must already be a function symbol of at least 2
arguments (`notation all__ 17`: the bound variable plus at least one more argument). An infix operator may instead be a binder:
its left operand contains the condition and its right operand is the body; and so may a mixfix shape of at least two holes, as
set.kurt's set-builder `{_|_}` is: its first hole contains the condition, its last one is the body.
A binder cannot also be prefix, `flat`, `sym`, chained, calculator-bound, variable, or already
used in a formula. `binder` gives a fixed scope rule, so it makes the symbol a constant and
reports `const SYMBOL ; added constant` when that role was not already explicit.
The symbol may also be named by its shape, as declared: `binder sum_(_,_)_`, `binder all__` are
`binder sum`, `binder all` (another shape is an error that says the declared one); it declares nothing new.

Examples. A quantifier of two arguments, the variable and the body, whose body reaches over `∧`:

    notation all__ 17
    binder all
    use all x x > 0 ∧ x < 5           ; read as (all x (0 < x)) ∧ (x < 5)

A binder with an argument outside its scope, as `sum` in analysis.kurt: the range `(1, n)` is
between the variable and the body, and the body takes `*` but not `+`:

    notation avg_(_,_)_ 65
    binder avg
    use (avg i (1, n) i * 2 + 1) = 0   ; read as ((avg i (1, n) (i * 2)) + 1) = 0

A mixfix binder, set.kurt's set builder: `notation {_}, {_|_}` and `binder {_|_}` make
`{ z ∈ Real | z > 0 }` bind `z` in both of its holes, as `∀ z ∈ Real ...` does.

**The body of a binder, and its power.** The notation of a binder with a space says how far its body reaches, with one power
for its last argument, the hole at its end: `notation sum_(_,_)_ 65`, as `notation -_ 72` says the power of its argument
(`binder sum 65` is an error that says so). Without a power the body is one tight argument, as `f x`. A power on a function
symbol that is no binder is an error where it is used: only a binder's body is read with it. The body is read with that binding power: the operators that bind tighter than
it are inside the body, the others outside. `sum i (1, n) i * 2` is `sum i (1, n) (i * 2)` (`*` is 70, `+` is 60: `sum i (1, n) i + 1` is
`(sum i (1, n) i) + 1`). Without a power (`notation sum_(_,_)_`, `binder sum`), the body is one tight argument:
`sum i (1, n) i * 2` is `(sum i (1, n) i) * 2`, and `P x > 0` is `(P x) > 0`. The binders of
minimal.kurt, lambda.kurt, sequences.kurt, continuity.kurt and analysis.kurt's `tends` are of this kind. A body that is an application is whole, `∀ x P x ∧ Q` is `(∀ x (P x)) ∧ Q`. Parenthesized
bodies read the same either way, and what Kurt prints is parenthesized. The power belongs to the notation and goes with
it through `load` (two files must declare the same one). It is for a binder with a space, not for an infix one. The theories use it: logic.kurt gives `forall`, `exists`, `existsunique` the
power 17 (comparisons, arithmetic and `not` inside the body, `and`, `or`, `implies`, `iff` outside: `∀ x x > 0 ∧ x < 5` is `(∀ x (x > 0)) ∧ x < 5`),
and analysis.kurt and integral.kurt give `sum`, `max`, `min`, `argmax`, `argmin`, `sup`, `inf`, `lim`, `integral`, `integrable` the power 65
(`*` and `/` inside, `+` and `-` outside: `sum i (1, n) i * 2 + 1` is `(sum i (1, n) (i * 2)) + 1`).

**Several variables.** `nested forall, exists` (logic.kurt) says that the variable of these binders may be a list:
`∀ x, y P` is `∀ x ∀ y P`, and each name can have its own condition, `∀ x > 0, y > 0 P` (`∀ x > 0 ∀ y > 0 P`); a
condition after a list of plain names, `∃ x, y > 0 P`, is a `ParseError`. Only a binder of two arguments (the variable
and the body) can be nested, not `sum` or `lim`.

The scope of the bound variable is the condition and the *last* argument,
the body; arguments in between are outside of it, as in mathematics: in
`sum i (a, b) T` the range `(a, b)`, in `lim v a T` the point `a`. So in
`sum x (0, n) (sum x (0, x) x)`, the inner range `(0, x)` is the outer `x`.

A schema variable in the body of a binder normally stands for something
that does *not* depend on the bound variable — in `(∀ $x ($x = $T))`, `$T`
is one fixed term. A statement variable `%A` may depend on it (that's what
"forall-elim" is about), and so may a term variable `$T` of an axiom that
occurs as the *whole* body of a binder over the same variable, and
otherwise only inside binders over it or as the body of a `sub` for it, as
in the sum axioms `(sum $i ($a, $a) $T) = sub $i $a $T` and
`$a <= $b + 1 ⇒ (sum $i ($a, $b+1) $T) = (sub $i ($b+1) $T) + (sum $i ($a, $b) $T)` (see
`analysis.kurt`) — such a `$T` stands for any summand, which the axioms
only ever use for the bound `$i` or with something substituted for it —
or in the sum rule of derivatives, `(diff $v $a $S) ∧ (diff $v $a $T) ⇒
(deriv $v $a ($S + $T)) = ...` (`derivative.kurt`). Only an axiom (`use`,
`def`, `todo`) is read like this, and not the variables of the `∀`s it
writes out: a proven fact holds for every *term* in place of its
variables (a proof with `let c` is about terms `c`). This is decided by
the form of the rule alone: there is no way to declare a dependence
(`$T[$i]`, as in Isabelle) or a distinct-variable condition ("`$x` doesn't
occur in `$T`", as in Metamath): the form shows
where a dependence is meant, the kernel checks it, and no theory has needed
more. Anywhere else, `$T` can't depend on the bound variable, and a rule
that would need it can't be written.

**Conditions.** The "bound variable" position may instead be a condition on
it: `∀ $n ∈ Nat P($n)`, `∃ $d > 0 ...`, `lim $x > 0 0 (f $x)`. Unbracketed,
it is a relation whose left-hand side is the variable; its right-hand side
extends over infix operators (`∀ $x ∈ A ∪ B ...`) but stops at the first
function application, which is where the body starts -- except for `f(x)`
written without a space, which stays in the condition (`∀ $x ∈ Perp(M) ...`).
In parentheses, any condition works, `∀ ($x > 0 ∧ $x < 1) (P $x)`. **Which
variable is bound:** the first symbol of the condition, in the order it is
written, that is new or a variable and not bound by an enclosing binder --
constants, predicates and operators are skipped. So `∀ x ∈ M ...` binds a
new `x` (also a plain name outside of a block), `∀ ($a ∈ $G) ...` in a rule
binds `$a`, `∀ ($x < $y) ...` binds `$x`, `∀ c < x ...` with a constant `c`
binds `x`, `∀ (P $x) ...` with a predicate `P` binds `$x`, and in
`∀ (0 < e) (∀ (e < x) ...)` the inner binder binds `x` (`e` is bound
outside). Kurt decides this when it reads the line, before anything is
reordered (a `sym` operator sorts its arguments), and stores the variable
with the condition: the binder binds the same variable whenever the formula
is used later, whatever is a constant then (when a block closes, its
constants are free again). A printed formula reads back the same way. A
condition without such a symbol is an error ("has no variable to bind").

A condition is part of the formula: `∀ $x > 0 P($x)` is not the same
formula as `∀ $x ($x > 0 ⇒ P($x))`, and the engine doesn't treat it as an
implication. What a condition means is said by rules, like for any other
operator — for `∀` and `∃` in `logic.kurt`:

    use (∀ (sub $$x $$v %C) %P) ∧ (sub $$x $a %C)  ⇒  sub $$v $a %P                 "forall-cond-elim"
    use (sub $$x $a %C) ∧ (sub $$v $a %P)  ⇒  ∃ (sub $$x $$v %C) %P                 "exists-cond-intro"
    use (∀ (sub $$x $$v %C) %P)  ⇔  ∀ $$w ((sub $$x $$w %C) ⇒ (sub $$v $$w %P))     "forall-cond-def"
    use (∃ (sub $$x $$v %C) %P)  ⇔  ∃ $$w ((sub $$x $$w %C) ∧ (sub $$v $$w %P))     "exists-cond-def"

In a rule (`use`/`def`), a binder `sub $x $v %C` stands for *any*
condition: `$v` is the bound variable, and `%C` the condition with the
hole `$x` for it — matching `∀ ($y > 0) ...` gives `%C = $x > 0`, with
every occurrence of the bound variable in the hole. So `%C` never mentions
the bound variable itself, and `%C` may only be used with something
substituted for `$x`, as `sub $x ... %C` (checked when the rule is
stated). A binder with a condition never matches one without, so rules
for both kinds are written separately (see `lim` in `analysis.kurt`).

So from `∀ $x > 0 P($x)` and `1 > 0` follows `P 1` in one step
("forall-cond-elim"), while `∀ $x ($x > 0 ⇒ P($x))` takes a step of its
own ("forall-cond-def") — e.g. to close `∀ $c ($c ∈ A ⇒ $c ∈ B)` (the
definition of `A ⊂ B`) after a `let x ∈ A` block, which gives
`∀ x ∈ A (x ∈ B)`.

**Several quantifiers with conditions.** A step is one application of one rule, and a fact with conditions on two quantifiers,
`∀ x ∈ V ∀ y ∈ V ((x - y) = (2 * x - (x + y)))`, takes one "forall-cond-elim" per `∀`. Kurt does it for you when the line doesn't
follow in one step: with `a ∈ V` and `b ∈ V` known, the line `a - b = 2 * a - (a + b)` is checked with an extra step of its own, the
instance for the first `∀`, shown before it:

       ∀ (y ∈ V) ((a - y) = ((2 * a) - (a + y))) ; 9a by forall-cond-elim(V2, 7)
    9  (a - b) = ((2 * a) - (a + b))             ; by forall-cond-elim(9a, 8)

Two or three conditioned quantifiers are handled, and a condition may mention the variable before it (`∀ x ∈ V ∀ y > x ...`). If a
condition is not known, the line fails as before, and the message names it: "`V2` (line 4) has 2 quantifiers with conditions: it gives
this line by 2 "forall-cond-elim" steps, but `b ∈ V` is not known". The same fact without conditions, `∀ x ∀ y ...`, is stripped into
variables and is one step. (Each step has its certificate, the kernel is unchanged; doc/kurt-soundness.md §8.52.)

**Unique existence.** `logic.kurt` declares the binder `existsunique`, written
`∃! x P(x)` (`∃!` is one symbol; in the shell `\exists!`). Its meaning is its
definition, "existsunique-def": `∃! x P(x)` iff `∃ x (P(x) ∧ ∀ y (P(y) ⇒ y =
x))`; with a condition, `∃! x ∈ M P(x)` is `∃! x (x ∈ M ∧ P(x))`
("existsunique-cond-def"). Three rules follow from the definition and save
the steps through it: "existsunique-intro" (from `P(a)` and `∀ y (P(y) ⇒ y =
a)`), "existsunique-exists" (`∃!` gives `∃`), and "existsunique-unique"
(from `∃! x P(x)`, `P(a)` and `P(b)` follows `a = b`). They are axioms, since a
general proof would need `sub` in its lines; proofs/natural-deduction/
existsunique.kurt derives each of them from the definition alone, for a
predicate `P`. To use the witness, get `∃ x P(x)` and `pick` from it, or
unfold the definition.

**The description operator.** `logic.kurt` also declares the binder `the`: `the x P(x)` is the x
with P(x), a term made from a statement (`the n ∈ Nat P(n)` with a condition). Its one rule, "the",
is conditional on unique existence: `(∃! x P(x)) ⇒ ((a = the x P(x)) ⇔ P(a))` -- from `P(a)` and
`∀ y (P(y) ⇒ y = a)` follows `a = the x P(x)`, and from `∃! x P(x)` follows `P(the x P(x))`. Without
unique existence nothing follows about `the x P(x)` (the unconditional form would prove `false`:
nothing has `x ≠ x`, so `the x (x ≠ x) ≠ the x (x ≠ x)`). A choice operator (Hilbert's ε, "some x
with P(x)") is not there: on sets it brings the axiom of choice in unnoticed. `kurt --lean` reads
`the` as `Classical.epsilon`; the rule is a theorem there. The term has the sort of its variable
(`builtin the description`, §8.1): `the n P(n)` with `real n` is a number, `the X P(X)` with `set X` a
set, and with a variable without a sort, a term without one -- never a sort of the symbol `the`. A
condition gives no sort, as no fact does (`the n ∈ Nat P(n)` is a number only if `n` is). This is sound
since every sort has an object: the x with P(x) is chosen within the sort of x. finite.kurt's `size(A)`
is such a term, "the n with hassize(A, n)" ("size-of"). proofs/natural-deduction/the.kurt,
proofs/debug/the-has-the-sort-of-its-variable.kurt.

### 4.5 `flat` and `sym`

    flat OP     ; e.g. flat "+"
    sym OP      ; e.g. sym "+"

Both require `OP` to already be `infix`. They are two separate laws, and
each can be declared without the other: `flat` is associativity, `sym`
commutativity; the normal form of a term and the search use each on its
own. `flat OP` means a run of `OP`
doesn't nest two arguments at a time in the parsed term — `a + b + c`
parses to a single `(+ a b c)` rather than `(+ (+ a b) c)` (compare `parse
a + b + c` before and after declaring `flat`), and so do `(a + b) + c` and
`a + (b + c)`: they are the same term, and the order of the arguments stays
as written. `sym OP` means `OP`'s
arguments may be reordered when Kurt searches the theory for a match (the printed line keeps your order: `b + a` is shown as `b + a`, and
`A ∧ B` stays `A ∧ B`, also written `_∧_(A, B)`; the stored formula is the sorted one) — an
axiom about `a + b` also matches a goal written as `b + a`. An operator
that is *both* `flat` and `sym` (like `and`/`or`) gets its arguments
canonically sorted before matching, which means Kurt effectively does
*multiset* matching on it: `A and B and C` matches a stored `C and A and B`
directly, not just pairwise swaps.

`flat` alone is the law of an associative operation that isn't
commutative, the product of a group or of matrices (`flat +, times` and
`sym +` in matrix.kurt and field.kurt). From `P((a ⋆ b) ⋆ c)` with only
`flat ⋆`, Kurt gets `P(a ⋆ (b ⋆ c))` (the same term `a ⋆ b ⋆ c`), but not
`P(c ⋆ b ⋆ a)` or `P(b ⋆ a ⋆ c)`; with only `sym ⋆`, it gets `P(c ⋆ (b ⋆
a))` (each `⋆` swapped), but not `P(a ⋆ (b ⋆ c))`; with both, every order
and grouping. (A `flat` operator is a constant, see below: group.kurt's `⋆`,
a variable for any group's operation, has its associativity in the
definition of a group, `associative($G, _⋆_)`, instead.) Each of `flat`/`sym` can only be
declared once per operator (redeclaring raises an error), and if the
operator already has a partial `prop` signature (§5), that signature must
be consistent with binary use (both argument positions statement places, or
neither; no signature information beyond position 2).

Declaring `flat` or `sym` is a claim (associativity, commutativity), so it
must come before the operator is used in any formula, and it can't be made
for an operator that comes with one of Kurt's theories or its core (e.g.
`sym -` or `sym implies` is an error) — see "frozen operators" in §8.2.
It also fixes the operator's meaning, so either declaration makes it a constant. A `flat`
operator may also be prefix: `f_` and `_f_` are two operators, and flattening `_f_` keeps a
prefix `f` around it (`f (a f b)` stays as it is). Neither property can be attached to a binding
or variable operator.

### 4.6 `chain`

    chain OP1 OP2 ...     ; e.g. chain = <=  or  chain iff implies

Chains of relations, in one place: `a < b < c` on one line is read as `a < b and b < c` (below, for
every relation between terms, `prop OP 0`, declared in a `chain` or not), and the `chain` line, by the order of its
relations, gives the transitivity facts, so `a < c` follows from it in one step (with
number.kurt: "chain-trans->/>", see below for the name); a chain can also go on over indented
continuation lines. `chain` declares that the listed infix operators may be written one after another
across indented continuation lines, mimicking how mathematicians chain
(in)equalities: after a chain is declared, writing

    x = y
      < z

is sugar for two separate checked lines, `x = y` and `x < z` (the second
line's left-hand side is filled in from the previous line's right-hand
side, and the operator used is the *strongest* one seen so far in the
chain, by index in the declared list — this is why `chain = <` lets `= ,
<`-chains resolve to `<` once a `<` has appeared).

**A term on a line of its own.** The usual way to write an equation in two lines starts with the left side alone:

    (a + b) * c
      = a * c + b * c

A line that is a term (no statement) waits for the next line: if that is indented deeper and starts with a relation of a
`chain`, the two are the statement `(a + b) * c = a * c + b * c`, checked as one line (its output is at the line of the
relation), and further lines `  = ...` go on as above. Only the relations of a `chain` continue a term, so `  - x` after a
term is no continuation. Otherwise (the next line is not indented, starts with anything else, a block keyword, or the file
ends) the term line is the error it always was, "must be a statement", at the line of the term. The shell waits the same way,
so a file can be pasted into it; typing a term and then something else shows the error at that next line. Blank lines and
comments between the two lines don't matter.

Declaring a chain also generates real, directly usable transitivity
axioms — one for every ordered pair of the chain's operators, using the
same "pick the operator with the larger index" rule as the parsing sugar
above. For `chain = <= <`, that includes the familiar `$a < $b and
$b < $c implies $a < $c`, but also every *mixed* pair like
`$a <= $b and $b < $c implies $a < $c`. They are named "chain-trans-R/S", by the
two relations: `<` with `<` is "chain-trans-</<", `=` with `<` is "chain-trans-=/<" (a pair that two chains
share, like `=` with `=`, is generated once). With number.kurt, a line prints the names of its second chain,
`chain = >= >`: `a < c` from `a < b < c` is "by chain-trans->/>", from `a = b` and `b < c` "by chain-trans->/=",
from `a <= b` and `b < c` "by chain-trans->/>=". number.kurt reads `a > b` as `b < a`, so each rule of that chain
states the same as one of `chain = <= <`, read from right to left, and the search finds it first. So given `x = y` and `y < z` as
two separately-proven facts (not written as one continuation-line chain),
`x < z` is a single derivation step, citing the
auto-generated fact (the line's reason lists the facts in the order the search used them, not in the order of the chain) — you don't need to hand-write these per theory. A rule combines *two*
facts in one hop, the same as every other inference rule. Separate facts of three or more links still
need explicit intermediate steps (§6.1's single-hop limitation). A *fact* that is a chain of three or
more relations is different (todo 109): from `a = b <= c < d` (one fact, the conjunction of its links),
the line `a < d` follows, and so does any part of it that leads from the left side to the right side
(`b < d`, `a <= c`), when the relations combine to the line's relation. Its steps become facts of the
line, lettered like the parts of an assumption: each link by "and-elim", each combination by a rule
"chain-trans-R/S", each with its own certificate:

       a = b                 ; 8a by and-elim(ch)
       b <= c                ; 8b by and-elim(ch)
       c < d                 ; 8c by and-elim(ch)
       a <= c                ; 8d by chain-trans->=/=(8b, 8a)
    8  a < d                 ; by chain-trans->/>=(8c, 8d)

(proofs/debug/chain-of-three.kurt).

Relations can also be chained on a single line: `a = b <= c < d` means `a =
b and b <= c and c < d`, reusing each middle term. This applies to any infix
operator with a statement as its result and no statements as arguments (`prop OP 0`, e.g.
`=`, `≠`, `<`, `<=`, `in`), whether or not it is declared in a `chain` —
not to connectives like `and`, `iff`, `implies`. The operators of one chain
must have the same binding power: with `notation _<=_ 50 50, _<_ 50 50` and `=` at
`20 20`, `a = b <= c < d` is not a chain but `a = ((c < d) and (b <= c))`.
Parentheses switch it off:
`(a = b) = c` is still an equation between `a = b` and `c`. Since the
auto-generated transitivity axioms take a conjunction as premise, a chain of
two relations on one line like `a = b <= c` directly gives `a <= c` in one more step
(`proofs/arithmetic/chains.kurt`); with three, `a = b <= c < d`, `a <= c`
is not derivable in one step. A same-line chain can't be
continued on indented lines below it.

Continuation lines must be indented relative to the line that starts the
chain; writing the continuation at the same indentation is a `ParseError`,
not a chain. All declared chains together must form a DAG (no operator
ordering may create a cycle across different `chain` declarations) — this
is checked when the chain is declared.
Every member must be a constant, non-binding infix relation with a statement as its result. `chain` adds
those `const` and `prop OP 0` declarations when necessary and reports them explicitly; a
variable operator cannot acquire the generated fixed transitivity rules.

A chain has at most three operators (at most 9 rules). With `--strict` (§1), outside the
trusted theories, a `chain` generates nothing: each of its rules -- one for every ordered pair,
`($a Ri $b) and ($b Rj $c) implies ($a Rk $c)`, the later relation absorbing the earlier, so
`chain = <` is a different claim than `chain < =` -- must be a fact before the `chain` line, or
follow in one step (checked as a line is: the search, then the kernel); a missing one is an
error that lists the `show` lines to prove. The chain's notation (continuation lines, `a ≺ b ≺
c`) then uses the proved facts. Unproven, `chain R` for `x R y` meaning `y = x + 1` would give
`3 = 2`.

### 4.7 `alias`

    alias NEW OLD     ; e.g. alias "⇒" implies

`alias` gives an existing symbol an additional name, resolved *in the
scanner* (i.e. before parsing, with no inference step) — `implies` and `⇒`
are completely interchangeable everywhere, including inside axioms already
stored in the theory. This is different from `def` (§6.2), which
introduces a genuinely new constant that needs an inference step to
unfold (`equal-elim` for `def c = ...`; a `def P iff ...` is used directly as
an implication in both directions).

A declaration written with an alias is about its symbol: after `alias ⊆ subset`, `tex _⊆_ \subseteq`
or `chain ⊆` declare `tex`/`chain` for `subset` (a declaration of the alias itself would never apply,
since the scanner reads every `⊆` as `subset`).

**The words of Kurt's theories.** In the theories that come with Kurt (`src/kurt/theories/`), the
standard name of every symbol is ASCII, a word, and the Unicode symbol is its alias: `union` and
`∪`, as `implies` and `⇒`, `forall` and `∀`, `<=` and `≤`, `Nat` and `ℕ`. A
file may write either: `A ∪ B` and `A union B` are the same term, and a line is printed as it is
written, with the symbols of the line (`x ∈ (A ∪ B)` or `x in (A union B)`; the brackets and the
order of the arguments of a `sym` operator are Kurt's, and that order follows the standard names).
A line that Kurt derives keeps the symbols of the facts it comes from (a theory's rules are written
with `∪`); the listings and messages use the standard name: `syntax`, `theory`'s
declarations, an error message (`` `union` ``), a sort signature (`set _union_ 0 1 2`). `kurt --latex` writes a
word as its symbol (`union` is `\cup`, like `∪`), and `kurt --lean` names a symbol without a `lean`
declaration by its word (`subset`, `divides`, `times_d2`). Other files are free to declare Unicode
symbols as they like; but the words are symbols of the theories, so a file that loads set.kurt
can't declare a `union` of its own (a symbol is declared by one file only, §8.2).

| theory | word | symbol | | theory | word | symbol |
|---|---|---|---|---|---|---|
| set.kurt | `in` | `∈` | | equality.kurt | `neq` | `≠` |
| set.kurt | `subset` | `⊂` (and `⊆`) | | | | |
| set.kurt | `superset` | `⊃` (and `⊇`) | | field.kurt, matrix.kurt | `times` | `·` |
| set.kurt | `notin` | `∉` | | group.kurt | `star`, `iota` | `⋆`, `ι` |
| set.kurt | `union` | `∪` | | lambda.kurt | `lambda` | `λ` |
| set.kurt | `intersect` | `∩` | | lambda.kurt | `reduces` | `↦` |
| set.kurt | `emptyset` | `∅` (and `{}`) | | lambda.kurt | `steps` | `⇝` |
| set.kurt | `cross` | `×` | | lambda.kurt, modal.kurt | `proves` | `⊢` |
| set.kurt | `to` (in `f : A to B`) | `→` | | modal.kurt | `imp`, `equiv` | `→`, `⇔` |
| set.kurt | `compose`, `setminus` | `∘`, `∖` | | | | |
| propositional.kurt | `true`, `false` | `⊤`, `⊥` | | modal.kurt | `wedge`, `vee`, `neg` | `∧`, `∨`, `¬` |
| propositional.kurt | `implies`, `invimplies`, `iff` | `⇒`, `⇐`, `⇔` (and `≡`) | | modal.kurt | `bot` | `⊥` |
| propositional.kurt | `and`, `or`, `not` | `∧`, `∨`, `¬` | | modal.kurt | `box`, `diamond` | `□`, `◇` |
| logic.kurt | `forall`, `exists`, `existsunique` | `∀`, `∃`, `∃!` | | number.kurt | `<=`, `>=` | `≤`, `≥` |
| natural.kurt | `Nat` | `ℕ` | | number.kurt | `Real`, `Int`, `Rat` | `ℝ`, `ℤ`, `ℚ` |
| complex.kurt | `Complex` | `ℂ` | | sequences.kurt | `infinity`, `neginfinity` | `∞`, `-∞` |

modal.kurt's connectives are those of its formulas (terms), not the core's `implies`, `and`, ...:
hence `imp`, `wedge`, `vee`, `neg`, `bot` (`conj` would be complex.kurt's conjugate); `∅` is
`emptyset`, since `empty` is the empty context of lambda.kurt and modal.kurt. A Greek letter
has a word too: group.kurt's inverse `ι` is `iota`, as lambda.kurt's `λ` is `lambda`.

### 4.8 Inspecting the grammar

`syntax` (with no argument) prints every declared piece of syntax at every
open level; `syntax SYMBOL` prints just what's known about one symbol: `syntax -` every shape of the token (`_-_` and
`-_`), `syntax _-_` the infix one, each with its powers, `flat`, `sym`, `chain`, `prop`, sorts, `tex` and `lean`;
for a name without notation, `syntax c` says that it is an object (applied by the space, curried). `theory SYMBOL`
prints every fact in which the symbol appears, like grep (`theory -`: those with `_-_` or `-_`). For both at once,
see `info` (§4.9). `help KEYWORD` explains a keyword with examples, each with a comment on what it does.
`parse EXPR` parses `EXPR` without checking it and prints both its
s-expression form -- in the normal form Kurt stores and matches (`flat`
operators flattened, the arguments of `sym` ones sorted: `parse c + 1 + c`
gives `(+ 1 c c)`; the exception is `=` and `iff`, which are `sym` for the search but keep their written order: `parse b = a` gives `(= b a)`) -- and the same per-symbol syntax info as `syntax`.
`tokenize EXPR` shows the raw token stream before parsing. Each of
`notation`/`infix`/`prefix`/`postfix`/`brackets`/`arity`/`binder`/`nested`/`flat`/`sym`/
`chain`/`sort`/`prop`/`var`/`const`/`alias`, called with no
arguments, also prints its own currently-declared table.

### 4.9 Inspecting loaded theories

`load` alone shows which files are loaded, with their levels. A declaring keyword alone lists its
table across all open levels, each line as it would be declared, with its level and the file and line it
comes from (`const`, `notation`, `binder`, `sort`, `prop`, a sort name such as `real` for its signatures,
...). `syntax X`, `theory X` and `info X` ask about one symbol (§4.8). There is no listing by file (the
earlier `list natural`, `list const natural`): the line of each entry says where it comes from.

    load                     ; the loaded files
    const                    ; every constant, with where it was declared
    notation                 ; every notation
    syntax -                 ; how `-` is read: `_-_` and `-_`
    theory -_                ; the facts with the prefix `-`

## 5. Statements, terms and sorts

### 5.1 Statements and terms: `prop`

Kurt has two categories of expressions: **statements**, what is proved, assumed and combined with
`∧ ∨ ¬ ⇒ ⇔ ∀ ∃`, and **terms**, the objects -- `any` and the sorts below it (§5.2), which form a DAG
(`field ⊂ ring` and `field ⊂ ordered` is fine; where two sorts meet, the meet must be one sort).
`prop` declares which places take statements:

    prop P, Q              ; P and Q are statements (propositional constants)
    prop even 0            ; `even n` is a statement: the result place 0
    prop _∧_ 0 1 2         ; `∧` takes two statements and is one (an operator by its shape)
    prop _=_ 0             ; `a = b` is a statement; its places 1 and 2 are terms

Position `0` is the result, `1`, `2`, ... the arguments; `prop P` is short for `prop P 0`. The line says
what it declared, one line per symbol (`prop P ; statement places declared`). Every
place is a statement place or a term place: **a place `prop` doesn't name is a term place.**

**A statement is not an object:** a statement at a term place is a type error --
`c = (A ∧ B)`, `A ∈ M`, `f(A ∨ B)` for an `f` whose argument is a term -- and so is a term at a statement place. Statements are compared
with `⇔`, not `=`. The search and the kernel agree (no step puts a statement in
for a term variable), and what the Lean export says (statements are `Prop`, terms `Obj`).
Truth values as objects (a function into {true, false}, a Boolean algebra) are terms of a sort of
their own (`sort truth`), never statements.

**`prop` is no sort**: `sort prop` and `sort any prop` are refused, `sort` doesn't list it, no term
fits a statement place.

**Statement variables.** `%A` is a statement variable, by its sigil -- as `$x` is a term variable:
in propositional logic, the propositional variable; in a rule of first-order logic it may contain
the rule's term variables (`∀ $x %A` with `sub $x $t %A`). `var p` with `prop p` is the same with a
plain name (§3.2). A statement variable is **schematic**: free in a `use` or a `show`, it says "for
every statement" -- `use false implies %A`, `show %A ∨ ¬%A` -- and the search puts any statement in
for it. **Binders range over terms:** `∀ p (p ∨ ¬p)` with a statement `p`, and
`∀ %A ...`, are type errors -- nothing is lost, the schema says the same, and no file needed a
statement bound inside a formula (proofs/soundness/binders-range-over-terms.kurt). So `let`, the
introduction of `∀`, fixes a term only: a proof about `%A` needs no `let` -- the claim's `%A` is one
statement throughout the proof, an `assume` holds it fixed (proofs/soundness/let-fixes-a-term.kurt).

**First use.** A new operator applied to statements gets those places at its first use, and that is
final, like the first sorted use of §5.2 (`notation _xor_ 20 20`, then `A xor B` with statements `A`, `B`: `xor` takes two
statements, `c xor d` with terms is then a type error); a new constant used as a statement becomes
one. Kurt prints the declaration it inferred, for example `prop P 0 ; added statement places`,
next to `const P ; added constant`. Use explicit `prop` declarations where stable vocabulary and
early typo detection matter; `--strict` additionally rejects undeclared symbols.

Only `use`/`show`/bare top-level claims are required to be statements overall (the error is "must
be a statement"); a binder's body is what the binder says -- a statement for `∀`, `∃` and
`{x ∈ A | F}`, a term for `sum`.

### 5.2 Optional user sorts

General sorts are optional. A theory that declares none has only the two categories of §5.1,
statements and terms (all of sort `any`).

Declare any additional categories a theory needs:

    sort nat, vec
    nat a, b
    vec v, w

Each new sort name becomes a declaration keyword with the same positional notation as `prop`:

    nat _+_ 0 1 2          ; result and both arguments are natural numbers
    prop _<_ 0             ; the result is a statement
    nat _<_ 1 2            ; both arguments are natural numbers
    vec · 0 2              ; vector result and second argument
    nat · 1                ; natural-number first argument

A convention of the theories, not a rule of the language: **sorts are lowercase, sets are
capitalized.** `real x` says what kind of thing `x` is (a sort, syntax); `x ∈ Real` is a fact about
`x` (a set, an object a fact can be about). The number sort is `real` (set.kurt, `real ⊂ set`;
Kurt computes exactly with the rationals among them), the sets of numbers are `Nat`, `Int`, `Rat`,
`Real` (`ℕ`, `ℤ`, `ℚ`, `ℝ`).

All sorts are inhabited (a model has at least one object of each, doc/kurt-spec.md §2.2): a file that
declares a sort and names no object of it -- no constant of the sort or of a smaller one, no numeral --
gets a warning at its end ("the sort `vec` ... has no constant in this file"), since it assumes one.
A sort that a theory of Kurt declares (`real` of set.kurt, `typing` of lambda.kurt) is not warned about: the file does not declare it.

Position `0` is the result; positions `1`, `2`, ... are arguments. A symbol without positions is
short for result position 0, so `nat a` means `nat a 0` -- for a symbol that is not an operator:
`nat a` declares an *object* of sort `nat`. So an object stays one: after `set f`,
`arity f 1` (or `prefix`, `infix`, `postfix`) is an error, and after `arity f 1` the sort of `f`'s
values is written with its place, `set f 0` (`set f` alone is an error). A function symbol whose
values are sets is `arity f 1` followed by `set f 0`; `f` itself is not an object then (`f = g` is a
type error), unlike a mapping of set.kurt, `set f` with `f : A → B`. The value `f(a)` of such an object has
no sort, whatever the sort of `f` and wherever it stands (todo 103): it is fixed by `f` and `a`, so neither
`set f` nor a sorted place may claim one for it, and no sort is inferred for `f` from the place of its
values. `f(1) + 1` is a type error that says so; a number equal to `f(1)` comes from number.kurt's
"real-number" (`$x ∈ Real ⇒ ∃ $k ($k = $x)`, `$k` a number): `f(1) ∈ Real` by "apply-in", then
`pick y with y = f(1)` for a `real y` (proofs/debug/value-of-a-mapping-has-no-sort.kurt). Where the
values of `f` all have one sort, say so before anything is said about `f`: `set f(_)` (after `const f` or
`var f`), and `f(S) ⊂ f(T)` is a statement (proofs/classics/knaster-tarski.kurt). It is a claim about `f`, like
its sort (that such an object exists is assumed, so `--strict` refuses the declaration, as `flat`; in the
ZF model of the Lean export every object is a set): a fact about a variable `h` with `set h(_)` is used only
for an `h` whose values are sets too, and a bound variable has no such sort (proofs/soundness/sort-of-the-values-of-a-mapping.kurt). A symbol defined
by a `def` (`def coset($a) = {...}`) has the sort of its definition without it. Unmentioned positions remain
unconstrained. Different sorts may describe different positions of one operator, but one position
cannot have two sorts. A sorted variable remains constrained when Kurt instantiates it as part of
a rule, including after the rule crosses a `load`; proof search and the certificate kernel both
check the constraint.

#### Subsorts

An item of a `sort` line is one name, or a chain of names read like `chain` (§4.6): `sort set real
int` declares the names that are new and makes `int ⊂ real ⊂ set`; commas separate items, `sort set
real, set vec` gives `set` two subsorts. The relation is a DAG with its transitive closure (`int ⊂
set` too); a cycle is an error, also one that a `load` would make. The line says what it
declared:

    sort set real int                          ; real ⊂ set, int ⊂ real

A value of a sort fits a position or a variable of the same sort or of a bigger one: a number
fits where a set is required (`3 ∈ {3}`), a set doesn't fit where a number is (`{1, 2} + 0` is a
type error). A sorted rule stays strict: a rule about the numbers never applies to a set, and one
about the sets applies to a number. A sort name where a symbol is declared is refused with a hint
(`set real` -- "a subsort is declared with `sort set real`"). `sort` alone lists the sorts and the
subsorts with where they were declared.

`any` is the sort of all objects, every sort is below it, and every symbol without a sort is over
all objects: a variable, a bound variable and a block's constant, inside a formula as at its top
(`∀ x (x ∈ A ⇔ x ∈ B)` is about all objects wherever it is written, so it meets "extensionality"),
and a constant until a use gives it a sort. `set` and `real` (set.kurt) are restrictions below `any`, `real ⊂ set`: a binder over the
sets is one over fewer objects, like one over the numbers. set.kurt declares the places that are
sets (`set _∈_ 2`, `set _⊂_ 1 2`, `set _∪_ 0 1 2`, ...) and has no `default`: an element (the left of
`∈`, an element of `{a, b}`, the variable of a set-builder, a component of a pair) is any object.

A fact gives no sort: `x ∈ Nat` says nothing about the sort of `x` (sorts are syntax, facts are
semantics). `∀ x ∈ Nat` ranges over the numbers where `x` is a number by its places (`x + 1`) or by
`default real`; natural.kurt's induction applies to it only then, so a proof about numbers
writes `default real`. There, `∀ n (n ∈ A ⇔ n ∈ B)` is about the numbers only and doesn't meet
"extensionality"; for sets of numbers number.kurt has "ext-real": `(∀ n (n ∈ A ⇔ n ∈ B)) ∧ A ⊂ Real ∧
B ⊂ Real ⇒ A = B`, with the set `Real` of all numbers ("real-all": every number is in it) and `Int ⊂
Real`, `Rat ⊂ Real` (natural.kurt adds `Nat ⊂ Real`) -- rules with proofs in Lean, not a link between sorts and sets
(proofs/natural-numbers/sets-of-numbers-are-equal.kurt). `ℕ`, `ℤ`, `ℚ`, `ℝ` (typed `\N`, `\Z`, `\Q`,
`\R`) are aliases of `Nat`, `Int`, `Rat`, `Real`. The elements of a set written by its elements (`{1, 2}`, `{0, 2, ...}`) have
the sort of the elements. A polymorphic rule writes its bound variable `$$x` (logic.kurt: `∀ $$x %A
⇒ sub $$x $a %A`): it is used for a binder over any sort, and the checker verifies that `$$x`
occurs only in its binder, in `sub`s and as a side of `=`.

#### Inference and `default`

A symbol without a declared sort takes the sort of its first sorted use, in every file: with
`real _+_ 0 1 2`, `const x` and then `x + 0 = x` make `x` a number; `x ∈ A` makes `A` a set. The line that
gives a symbol its sort says so, like an inferred `prop` signature, before the line (where the
declaration would be written in the file):

       real x                         ; sort inferred
    7  x + 0 = x                     ; by add-identity

`info x` shows the sort and how it came (`real x 0 ; level 1, f.kurt:7 (inferred)`), and so does the
hover of the line in an editor. `=` is polymorphic: it gives no sort.

Where a use also takes smaller sorts -- the left of `∈` takes any object, and a number fits -- the
`default` of the file decides, if it fits; without one, the position's own sort (`x ⊂ A`: a set).
The default decides only at an element (the left of `∈`, an element of `{a, b}`), not at a set:
in `$a ∈ $A`, `$A` stays a set. Before its first sorted use (`x = y`: `=` gives no sort) a symbol
has none: it is any object.

**The first sorted use is final.** No later line changes the sort of a symbol: `x ⊂ A` makes `x` a
set, and a later `x + 1` is a type error, also though a number is a set. To use it as a number,
declare it before its first use (`real x`); a number fits wherever a set is required. The message
says both places and what to declare:

    TypeError: `x` has the sort `set` (inferred at line 3), but here it is used as `real` -- the first
    sorted use decides; to make it a `real`, declare `real x` before that use

A fact gives no sort -- `b ∈ Nat` doesn't make `b` a number -- and the message says that too, when
such a fact is known. A declared sort, the sort of a defined symbol (`def c = R`: the sort of `R`),
the sort of a witness (`pick w with ...`: the sort of the existential's variable) and that of a
symbol of a loaded file are final as well.

`default SORT` (only after `sort SORT`; not `prop`; at the top level of a file, not inside a block):
from this line on, every `$` variable, operator position, bound variable and new constant of this
file without a declared or inferred sort gets SORT -- an operator's positions at its first use
after the line, except a statement place, and a binder's variable with the binder (`sum i (0, n) i`:
`i` a number). A file says `default` once, at the top level; a second one is an error (inside a
`sandbox` or `expect`, whose content is discarded, once more). Otherwise a reader would have to find the
last `default` above a line to know the sort of a new name in it -- the reason why `calc on`, too, is said
once (§10). It doesn't cross `load`, but the sorts
it gave to the file's symbols do, as sorts do. `default` alone names the one in force (`; no default sort` when there is none). `default any`
is the same as none: a symbol without a sort is any object anyway, and a constant gets its sort at
its first sorted use. number.kurt,
natural.kurt, divisibility.kurt, interval.kurt and the analysis theories have `default real`; set.kurt,
group.kurt, field.kurt and vectorspace.kurt have none (their symbols are over all objects). A proof file has none, unless it wants one: after `default real`, every
symbol that has no other sort is a number. "No other sort" includes what the line itself says: in
`use A = {n ∈ Nat | n > 2}` the other side of `=` is a set, so a new `A` is a set there, not a
number (`proofs/soundness/default-yields-to-equality.kurt`).

Without a `default`, the variable place of a binder of the file gets the sort of its variable at the
binder's first use, from the variable's places in the binder -- or, where the body is a schema, from
what the `sub`s of the line put in for it: after `binder lam`, `use ap (lam $x M) N = sub $x N M`
with `N` a `tm` says `tm lam 0 1 ; sort inferred`, so the rule is about `lam` over the `tm`s, like
the `lam x (ap x x)` it is used for (its `x` is a `tm` by its places). Without that place the
rule's `$x` has no sort, its binder is over all objects, and a binder over all objects is not one over
`tm` (§5.2; only a `$$x` stands for a binder of a smaller sort).
`proofs/logic-encodings/hol-lambda-schema.kurt`.

Variables (`$x`, a `var`, a bound variable) get their sorts per formula, from all their places in
it -- the same formula always reads the same; a constant of a block keeps the sort it got there
when the block closes: `let x`, then `x + 1 > x`, gives `∀ x (...)` over the numbers, also if the
last line doesn't mention arithmetic (the kernel checks it, doc/kurt-kernel.md).

#### A checker sort versus an object-level carrier

`sort nat` and `const Nat` express different design choices. A sort belongs to Kurt's checker:

    sort nat
    nat n

This constrains where `n` may occur, but `nat` is not a term, set, or proposition. In contrast,
`natural.kurt` declares `Nat` as an object-level constant (of sort `set`). Together with membership
from `set.kurt`, `$n ∈ Nat` is an ordinary mathematical proposition that can occur in assumptions
and theorems. The two don't meet: `n ∈ Nat` gives `n` no sort, and a checker declaration `real n`
does not prove `n ∈ Nat`.

A sort property does not decide whether a symbol is a constant or variable, just as `prop`,
`infix`, and `arity` do not. Write `var a` or `const a` when the role matters; otherwise the usual
first-use rule still applies. A declared sort name is reserved and cannot also be a term symbol or
Kurt keyword. Sort declarations and signatures must precede the symbol's first use.

For a binding operator, the declared sort of its first position also types a fresh bound name in
the body. `sub x a A` preserves the result sort of `A`; if `x` has a sort, its replacement `a` must
have it. A rule of logic.kurt, written with `$$x`, is used for a binder of any sort (`∀ x` over
the numbers): its bound variable stands for the binder's, and each `sub` checks the sort of what it
puts in -- all `$$` binders of one use over the same sort, and only a rule whose `$$` variable
occurs nowhere else but in `sub`s, `=` and where it is bound; "extensionality" (`$c` in its body)
is about all elements, and for the numbers alone it would make `∅ = {∅}` (doc/kurt-soundness.md
§8.41-§8.42).

#### Order-sorted logic, and why it is sound

These sorts make Kurt an order-sorted logic: a partial order of sorts with `any` on top, values
that fit wherever a bigger sort is required, and rules for every sort at once (`$$x`). What makes
that sound -- every variable has a sort, substitution respects it, binders are the same only over
the same sort, one sort per use of a polymorphic rule, `$$x` only where the sort doesn't matter,
non-empty sorts, a meet for every two uses of a symbol -- and where each is enforced (by the search
and again by the kernel) and tested (`proofs/soundness/`, Lean) is in doc/kurt-soundness.md §10.
Restriction (from a `∀ x P` over `set` to one over `real`) and widening (from an `∃ x P` over `real` to one over `set`) are no rules:
`let` with "forall-elim" and `pick` with "exists-intro" do them (proofs/restriction-and-widening.kurt).

Every top-level `sort` declaration crosses `load` as part of the theory's public vocabulary, even
if no exported fact uses it yet; so do the subsorts. Sort
signatures cross with the symbols that exported facts need (not those of `$` variables: their
sorts are in the facts), and all declarations retain their source locations. A sort is declared by
one file only (set.kurt declares `set` and `real`, and number.kurt loads set.kurt). Inspect them with:

    sort                     ; `any` plus every user sort, and the subsorts
    nat                      ; every nat signature
    term                     ; the signatures of the sort `term` (lambda.kurt)

Generic equality deliberately remains polymorphic: `prop _=_ 0` constrains its result but leaves its
two operands unsorted. A theory may add more specific operators when it wants stronger checking.

**Overloading.** An operator may have a second signature on the same places for a sort that fits the
first one (`real ⊂ complex`): `+ - * / ^` of number.kurt have one on `real` and, after `load complex`, one
on `complex` (complex.kurt). A signature is of one sort at all its places (`complex _^_ 0 1 2`: the
exponent of `z ^ 2` is a complex number too), so `abs : complex -> real` can't be one -- complex.kurt
has `cabs`. A term gets its *least sort* from its syntax: `1 + 2` and `x + y` for
reals are `real`, `z + 1` with a complex `z` is `complex`, so `(1 + 2) < 3` is well-sorted and `z < 3` a type
error (`<` is on `real`). A law of the reals is not used for a complex value (`z + 1` doesn't fit
its `real` variable); complex.kurt has the same laws for `complex`. A new constant at a place of an
overloaded operator is inferred to be the smallest sort (`x + 1`: a `real`); a complex one is declared
(`complex z`). Only a theory of Kurt can add a signature to an operator of another file; a signature
for unrelated sorts (`real`, `vec`) is not possible;
doc/kurt-kernel.md §8.5 has the soundness argument.

**Widening a place.** A second signature at some argument places, not the result, of a sort above the
one they have, widens them: sequences.kurt has `real converges 1 2 3` and then `ereal converges 2`, so the
limit of `converges n L T` may be ∞ or -∞ (sort `ereal`, `real ⊂ ereal`). It is one signature, the larger
sort at those places: a value of `ereal` fits there, and a rule with a `$L` that also stands at a `real`
place (`abs(... - $L)`) is about numbers only. The smaller sort is what a new constant there is inferred
to be (`let L`, then `converges n L n`: `L` is a number, as before the widening), and also a `$` variable
that has no other place (`(converges $n $L $T) ⇒ (lim $n ∈ Nat ∞ $T) = $L` is about a real `$L`); a variable for
every value is declared (`ereal $u`). The result is unchanged, so every term keeps its sort
(proofs/debug/widening-a-place.kurt, proofs/soundness/infinity-is-no-number.kurt).

**A table of sorts per operator.** The places in a sort line are the argument positions of the
symbol: `0` for the result, `1, 2, ...` for the arguments. An operator is named by its shape, and the
token `-` is two operators with a table each: `complex _-_ 0 1 2, -_ 0 1` (complex.kurt) gives the
infix `a - b` (places 0, 1 and 2) and the prefix `- x` (places 0 and 1) their overload along a chain
of sorts (doc/kurt-spec.md §2.3a). A sort line for a symbol of a theory of
Kurt is refused ("it would change the meaning of `-`"), as are `brackets` and `chain` for it.

### 5.3 Operators are not objects; functions as values are mappings

An operator -- a function symbol (`arity f 1`), `+`, `∪`, a predicate -- is not an object: it is
applied, never compared, quantified over, or passed where a term is required. `f = g` for two
function symbols, `P(f)`, a `∀ x` instantiated with `f`: each is a type error ("`f` is an operator
without its arguments -- an operator is not an object; a function as a value is a mapping"). The one
exception is an *operator parameter*, a place where a defined predicate takes an operator: group.kurt
defines `group($G, _⋆_, $e, ι_)` with the operator variables `⋆` and `ι`, so `group(R, _+_, 0, -_)`
passes `+` and `-` there -- a schema, which the definition unfolds into first-order formulas about `+`
and `-`.

A function that is a value is a *mapping* of set.kurt: a set of pairs, `f : A → B`, applied by
`f(a)` (`f a` is the same term). Mappings are objects: they are compared (two mappings from `A` that agree on
`A` are equal, "function-extensionality"), they are elements of sets, a quantifier ranges over them.
`f : A → B` is the mixfix `_:_→_` (§4.3), read as `f ∈ map A B`: `map A B` is the set of all mappings
from `A` to `B` (in LaTeX `B^A`), and `:` and `→` are no symbols of their own (`x : A` and `A → B` alone
are errors). Like every fact, `f : A → B` gives `f` no sort; declare `set f`
(proofs/set-theory/function-extensionality.kurt):

    set f, g
    use f : A → B
    use g : A → B
    use ∀ a ∈ A (f(a) = g(a))
    f : A → B ∧ g : A → B ∧ ∀ a ∈ A (f(a) = g(a))
    f = g                                 ; by "function-extensionality"

*Why.* If an operator were also a value, `f = g` would rewrite `f c` to `g c`, `P(f)` would be a
formula, and `∀ k` would include the operators. That has no
first-order meaning: the soundness argument (doc/kurt-kernel.md §8) models an operator as a total
function, not as an object, and in the model of the Lean export -- ZF sets -- `∪` or a field's `+`
as an object would be the graph of an operation on all sets, a proper class. A bare operator would also
have the sort of its result, so with `real f 0 1` the function `f` would count as a number (`f + 0 = f`
well-sorted, and a fact about all numbers applied to `f`). Making operators first-class objects
would mean an applicative semantics, a sort of its own for operator values and a Lean model
with objects that are no sets -- higher-order logic through the back door. Kurt stays first-order:
operators are applied, mappings are the functions one can talk about, and the operator parameters of
structures are schemas. The search (`bare_operator_for`), the kernel (`k_has_kind`) and the type
check (`bare_operator_as_value`, `operator_parameters`) agree on it.

### 5.4 Operator variables: `var ⋆` with `notation _⋆_ 70 70`

An operator is not an object (§5.3), so a definition or theorem that holds for *every* operation --
a group, a field, "associative", "reflexive" -- can't take the operation as an argument. Kurt
uses an **operator variable** instead: a symbol that stands for an operator. It is declared in two
lines, its shape and `var`, both before its first use:

    notation _⋆_ 70 70      ; its shape: an infix operator of two arguments, as `+` is
    var ⋆                   ; ... and a variable: it stands for any operator of that shape

    notation ι_             ; a function symbol of one argument (§4.3; `arity ι 1` for short)
    var ι                   ; ... as a variable: it stands for any operator of one argument

    notation _R_ 20 20      ; a relation: an infix operator ...
    prop _R_ 0              ; ... whose value is a statement (place 0, §5.1)
    var R

Any shape can be a variable: an infix, prefix, postfix or mixfix operator (`notation`) or a function
symbol (`notation f_`, or `arity`). Without a `prop`, its arguments and its value are terms. A relation written as a
function, `prop R 0`, `var R`, is applied as `R(x, y)`. A `var` of a symbol that is already a constant
or already used in a formula is an error (``symbol `c` is already used as a constant``, ``symbol `_⋆_`
has been already used in a formula``). `group.kurt` writes `notation _star_ 70 70`, `alias ⋆ star`,
`var star` for its operation, and `notation iota_`, `alias ι iota`, `var iota` for the inverse: the word
is the standard name, the symbol its alias, declared before the `var`: an alias of a symbol that is
already a variable is an error that says to write the alias first (``write the `alias ⋆ star` before the
`var` ``). Its rules:

1. **In a rule, an operator variable matches an operator by itself.** `$a ⋆ $b` matches `x + y`
   and `x mix y` and `a ⋆ b`, through the unifier (`⋆ := +`), not as a hole at a term (§8.1);
   `ι $a` matches `- x` and `inv x`. The properties of the operator it stands for (`flat`, `sym`)
   apply as usual.
2. **An operator parameter is a place where a defined predicate takes an operator.** In the
   definition it is written with its holes (§4.3), `def selfinverse($A, _⋆_, $e) ⇔ ...`, and so at
   a use, `selfinverse(R, _mix_, e)`, `group(R, _+_, 0, -_)` (`(mix)`, `(+)` is an error). This is the only place where a bare operator is allowed.
3. **A definition with an operator parameter is a schema.** `use selfinverse(R, _mix_, e)` unfolds
   into the first-order formula `e ∈ R ∧ ∀ a ∈ R (a mix a = e)` about the actual `mix`: no
   operator is ever a value, so the soundness argument stays first-order.
4. **The operator passed must fit the parameter.** The declarations of the operator variable fix the
   signature of the parameter: its number of arguments and its statement places
   (`prop`). The operator passed must have the same number of arguments and the same statement places,
   whatever its shape: prefix, postfix, infix, mixfix or a function symbol. So `ι` takes `-_`, `_!` and `inv_`
   (`group(R, _+_, 0, inv_)`; an instance is a tree, nothing in it is parsed again, and each node prints
   in the shape of its own symbol; the bare name `inv` is an error that says to write `inv_`). Where a side has no declared shape, that is not compared, nor the statement places
   of an operator passed that is new (unused, no `prop`: its first use decides them, §5.1). A mismatch is a type error at the argument
   (with group.kurt and number.kurt, `proofs/errors/operator-argument-fits-parameter.kurt`):

       use closed(G, _and_)     ; TypeError: `_and_` takes statements, but the parameter `_⋆_` of `closed` takes terms
       use closed(G, _<_)       ; TypeError: `_<_` is a relation (its value is a statement), but the parameter
                                ; `_⋆_` of `closed` is an operation (its value is a term)
       use closed(G, -_)        ; TypeError: `-_` is a prefix operator of one argument, but the parameter
                                ; `_⋆_` of `closed` is an infix operator of two arguments

   The binding powers are not compared, nor the sorts: the definition is parsed once, with the
   powers of the parameter, and its instance is a tree in which nothing is parsed again (`a ⋆ (b ⋆ c)`
   with `⋆ := +` is `a + (b + c)`, whatever the powers of `+`). A line written by hand, such as the
   unfolding in the example below, is read with the powers of the actual operator.
5. **Everything else with an operator is refused.** An infix operator without brackets at an
   argument is a parse error (``token `+` cannot start an expression``). `_mix_ = _mix_` is a type
   error (an operator is no object), and so is quantifying over it (`∀ ⋆ (x ⋆ x = x)`).
6. **The `var` stays in its file.** Only the `notation _⋆_` is exported by `load`, not the `var`: a
   file that loads `group.kurt` can use `⋆` as an operation of its own (tutorial 24).
7. **It replaces namespaces** (§11.2): "which `+`" is something you pass in, not something you look up.

Example (`proofs/debug/operator-variable.kurt`):

    load propositional, equality, logic, set
    notation _⋆_ 70 70
    var ⋆
    notation selfinverse(_,_,_)
    def selfinverse($A, _⋆_, $e) ⇔ $e ∈ $A ∧ ∀ $a ∈ $A ($a ⋆ $a = $e)   "selfinverse"

    notation _mix_ 60 60                       ; a word as the operation of this file
    const R, e, x
    use selfinverse(R, _mix_, e)
    use x ∈ R
    e ∈ R ∧ ∀ a ∈ R (a mix a = e)        ; "selfinverse" unfolded, with `⋆ := mix`
    ∀ a ∈ R (a mix a = e)
    x mix x = e

A **relation** is a parameter in the same way: with `notation _R_ 20 20`, `prop _R_ 0`, `var R`,
e.g. `def reflexive(_R_, $A) ⇔ ∀ $x ∈ $A ($x R $x)` and `reflexive(_<=_, A)`; `reflexive(_+_, A)` is a
type error (`_+_` is an operation).

## 6. The theory: making and using claims

The **theory** is the accumulated list of `Formula`s (axioms, definitions,
and proven facts) currently in scope. Kurt is a single-pass checker: each
top-level statement is scanned, parsed, type-checked, and evaluated in
order, and generally either succeeds (and is appended to the theory) or
raises an exception (and, in a file, stops checking).

### 6.1 Bare claims

A line that's just an expression (no leading keyword) is a **claim**: Kurt
tries to derive it from the current theory and, if it succeeds, adds it to
the theory. If it's a conjunction, each conjunct may be derived separately
and then combined via "and-intro" (this, "impl-elim"/modus-ponens
against every formula currently in scope, and "top-intro" for the literal
symbol `true` are the primitive rules hard-coded in Python; the engine also
uses an `iff` fact as an implication in both directions, computes "by calc",
closes `case` blocks "by case-elim", and generates the "chain-trans-R/S" rules
of a `chain` -- see §8.1). Derivation is a *single* hop: given `A`, `A implies B`, and `B
implies C` all separately in the theory, deriving `C` in one step is *not*
automatic — you must first derive `B` as its own line.

When a claim fails, Kurt says that no one-step derivation was found and shows at most three
relevant rules whose conclusions match the goal, together with their missing premises. These are
bounded search diagnostics, not proof certificates and not a claim that the formula is false.
The structured form is available as `CheckResult.failure`, in the failing JSON event, and in the
LSP diagnostic's `data.failure` field.

Where the claim and every fact of the context are propositional, Kurt also looks for a
**counterexample** by truth table: an assignment of the atoms that makes every fact true and the
claim false. If there is one, the explanation ends with a line like

    a counterexample: with `A` false, `B` false and `C` true, every fact holds but the claim doesn't -- it does not follow from these facts

(here for the claim `B` from `A ⇒ B` and `A ∨ C`), and `failure.counterexample.assignment` has
the assignment, `{"A": false, "B": false, "C": true}`. Unlike the missing premises, this is a
statement about the claim itself: no proof of any length derives it from these facts. The
connectives with a truth table are `∧`, `∨`, `¬`, `⇒`, `⇔`, `true` and `false`; any other
statement (`A`, `P a`, `x ∈ B`) is an atom whose truth is free, so a fact with a quantifier or an
object variable (`$x`) -- every rule of logic.kurt, equality.kurt and the theories on them has
one -- or with a statement under an operator the table doesn't know (`A ⇐ B`) means the facts
can't be evaluated, and nothing is said, whatever the atoms: in practice, counterexamples come
in propositional contexts (the core, propositional.kurt, `prop A, B`). The rules of propositional.kurt, which are
schemas over statements (`%A ∧ %B ⇒ %A`), hold in every row. The table has at most 12 atoms and is given a fraction of a second; beyond
that, nothing is said either. When no counterexample is reported, nothing follows from that: the
claim may well hold, in more steps than one. The assignment is checked again, with an evaluator
separate from the one that searched for it, before it is reported; the check runs only after a
line has failed, so it never changes what Kurt accepts.

**Running time.** Since a claim is one step, its search is bounded: Kurt tries the facts, then the
rules whose conclusion can match the claim (found by an index on the top-level operator of the
conclusion), and for each rule the facts for its premises. What makes a line slow is
therefore not the length of a proof but how many rules could have concluded the claim, times the
size of the theory their premises are searched in: a theory with many rules for the same
conclusion (or rules whose conclusion is a mere schema, like "equal-elim") makes every line
that reaches them slower. The lessons and most proofs of this repository check in a second or
two, the larger theories (natural.kurt, field.kurt) in several seconds; `scripts/bench.py`
measures a set of representative files (before and after a change to the search). A `.kurtc` file (§1) makes a file that is checked
again much faster, since each step first tries its stored certificate.

One exception, for rewriting: a rewriting step (a chain `X = A` / `= B`, or a
claim that changes one place of a recent fact) may use a rule with
conditions, e.g. `$a ∈ K ⇒ 1 · $a = $a`, if the conditions are facts. Kurt
then derives the instance (`1 · b = b`, with the fact `b ∈ K` of line 12) as
a step of its own (`17a`, not printed) and rewrites with it; the reason names
the rule with the lines of its conditions, `by equal-elim(K7(12), 16)`. Both
steps have their certificates, which the kernel checks (`cert 17` and the
editors' hover show both). With `calc on`, an equation without conditions is
used the same way where the line has the instance computed: `A(0, A(0, 1))` to
`A(0, 2)` with `A(0, $n) = $n + 1` "A-zero" (the instance `A(0, 1) = 2`), `by
equal-elim(A-zero, 16)`; a condition the calculator gives (`1 > 0`) isn't named.

The first line of a chain, `L = R`, is rewritten like the later ones, as if
`L = L` (equal-intro) were the line before it: `a ⋆ e = a ⋆ (inv(a) ⋆ a)`
follows by "left-inverse" inside the term. And a line that changes up to four
places at once, `x + y = 0 + 0` from `x = 0` and `y = 0`, is checked place by
place: Kurt adds the lines in between as steps of their own (`17a`, `17b`,
...), each one rewrite with its certificate. Both are tried only when nothing
else gives the line.

A rewrite may also change a *part* of the arguments of a `flat` operator, where
flattening removed the node: in `x·x + x + (- x) + (- 1)`, the rule `$c + (- $c) =
0` rewrites `x + (- x)` (for a `sym` operator any part, otherwise only arguments
next to each other: `b · l · a` to `b · a · l`). The place is found by comparing
the line with the one before; the kernel flattens after substituting, as always.

A claim that's structurally identical to the last thing already in the
theory is logged as a restatement of it (`by 2`), without being added again.
Each checked line is logged with the short form of its certificate (§6.5):
the rule, applied to the facts it was used with -- `by 13(14)` is the
(unlabelled) implication of line 13 applied to the fact of line 14,
`by equal-elim(11, 10)` the rule "equal-elim" applied to lines 11 and 10,
`by 3` an instance of the fact of line 3, `by and-intro(12a, 12b)` a
conjunction checked conjunct by conjunct. The result of a block that closes
is numbered by the lines of the block, from the line that opened it to its
last one, `; 15-23 by impl-intro` (the `assume` at line 15, the block to line
23; with `false` at its end also `; 15-23 by not-intro`), and a step that uses
it names them: `by case-elim(14, 15-23, 24-30)`. A cited line that is only
admitted (`todo`, §6.3) says so: `by and-intro(5, 6 (todo))`. In front of a line of the file,
Kurt prints its number, and the reason goes without it; a derived line has no number in front,
its number is in the reason (`; 12a by and-elim(12)`, `; 15-23 by impl-intro`) -- `kurt
--no-line-numbers` prints every number in the reason instead (`; 4 by 2(3)`). If the line has a
comment of its own, the comment stays on the line, and the reason goes on the next line:

       4  B                                         ; modus ponens
                                                    ; by 2(3)

(A comment that ends with the line's reason, as `kurt --annotate` writes it, §1, shows the reason
once.) With `kurt --all-lines`, an empty line and a line with only a comment are printed too, as
written, with their numbers, so that the output reads like the file (by default they are not):

       1  ; modus ponens
       2
       3  use A implies B                           ; without proof

A file that is loaded prints nothing, and the events of `--json` and the editors are only the
lines that are checked.

Labelling (§6.2) isn't specific to `use`/`def` — it's the same mechanism
for *every* statement, keyworded or not, since they're all parsed through
the same `check_expr_label`. A bare claim can be labelled, and marked
`local`, exactly like an axiom can:

    use P implies Q
    use P
    Q  "derived-q"        ; a label on a bare, derived claim works too

and this is what actually decides whether `Q` is exported when this file
is `load`ed elsewhere (§8.2) — not whether it came from `use` or was
derived as a bare claim.

### 6.2 How to define things: `def` and `use`

    use EXPR              ; use EXPR "label"
    use EXPR local "label"     ; also use EXPR "label" local
    def SYMBOL = EXPR
    def SYMBOL iff EXPR

There are two ways to write what mathematicians call a definition, depending on what kind of
definition it is:

- Use `def` for a **conservative definitional extension**: one fresh name is introduced as an
  abbreviation for a term or property already expressible in the language.
- Use `use` for any broader defining principle, including a recursive, conditional, implicit, or
  characterizing definition. Such a statement is an **axiom** to Kurt, even when its label ends in
  `-def`.

For example, these only add names for expressions the language already has:

    def four = 2 + 2
    def square($x) = $x * $x
    def even($n) iff exists $k ($k in Nat and $n = 2 * $k)

Every accepted `def` is intended to be eliminable: expand the new symbol by its definition and the
theory says nothing new in its old vocabulary. Thus `def` expands the language without increasing
the mathematical strength of the theory. Kurt checks the syntactic conditions described below;
the soundness of that check is part of Kurt's trusted definition boundary.

A recursive definition is not such a simple abbreviation. Kurt currently has no termination,
constructor, or coverage checker with which to justify one as conservative, so write its equations
as explicit defining axioms:

    const fact
    use fact(0) = 1                                      "factorial-zero"
    use $n in Nat implies fact($n + 1) = ($n + 1) * fact($n)  "factorial-step"

The same applies when characterizing an existing object or notation, or when the defining equation
has conditions. `use` is the honest spelling: Kurt accepts the formula without proving existence,
uniqueness, termination, consistency, or conservativity. Such defining axioms can add genuine
mathematical strength and can make a theory inconsistent if they are wrong. Their necessary domain
conditions therefore belong in the formula. Kurt checks steps, not axioms: `use 2 = 3` is accepted
also with `calc on`, the calculator then gives `¬(2 = 3)`, and `false` follows by "bottom-intro":

    load number
    calc on
    use 2 = 3            ; without proof
    ¬(2 = 3)             ; by calc
    false                ; by bottom-intro(4, 3)

`load propositional` and `use false` is as short. `kurt --foundation` names the `use` that a result rests
on, and `--strict` rejects every `use` outside the theories.

**An axiom to opt into.** A theory can name an axiom without assuming it: a `def` of a statement
without parameters names it, and a file that wants it says `use` with that name. `set.kurt` does
this for the axiom of choice:

    def AC  ⇔  ∀ $F ((∀ $A ∈ $F ∃ $x ($x ∈ $A))  ⇒  ∃ $B ∃ $h ($h : $F → $B ∧ ∀ $A ∈ $F ($h($A) ∈ $A)))   "axiom-of-choice"

A file that loads `set` gets the name `AC`, not the axiom. `use AC` assumes it, and a line that
needs it unfolds the definition (`by axiom-of-choice(2)`, with `use AC` on line 2). Every result
that rests on it lists `use AC` in its foundation (`kurt --foundation`), so a proof that uses choice
says so, and `--strict` rejects `use AC` like every other `use`. The `def` itself is conservative: it
adds a name, not a fact about sets. Write the bound variables of such a statement with names the
theory gives no sort (`$h`, not `set.kurt`'s `$f`, which `set $f` makes a set): a binder ranges over
the sort of its variable (§5), and a file that restates the axiom would otherwise get a different one.

A schema is defined the same way, with a statement parameter: set.kurt's replacement (todo 116),

    prop replacement 0 1
    def replacement(%F)  ⇔  ∀ A ((∀ x ∈ A ∃! y (sub $p (x, y) %F))  ⇒  ∃ B ∀ y (y ∈ B ⇔ ∃ x ∈ A (sub $p (x, y) %F)))   "replacement"

and a file opts in with `use replacement(%F)`: with `%F` free, that one `use` stands for every
formula, the schema. Its foundation and `--strict` treat it as `use AC`. `F` speaks of the pair
`(x, y)` (an instance reads `snd (x, y) = g(fst (x, y))`, "fst" and "snd" make it `y = g(x)`); a
formula of two variables needs nested `sub` (todo 122). proofs/set-theory/replacement-image.kurt.

`use` adds `EXPR` to the theory as an **axiom** — accepted without proof.
It is only allowed at the top level of a file, or inside a `sandbox` or
`expect` (whose content is discarded anyway) — not inside a `proof`,
`assume`, `case`, `let` or `pick`, where the result would look proven
although it relies on the axiom (e.g. `assume A` with `use B` inside would
give `A implies B` "by impl-intro"). State axioms before the proof, or use
`todo` (§6.3) for a step you want to leave open. The same holds for `chain` (it generates
axioms), `load`, `inline`, and every grammar declaration (`infix`, `prefix`, `postfix`, `brackets`,
`arity`, `binder`, `flat`, `sym`, `alias`, `sort`): not inside a `proof`, `assume`, `case`, `let`
or `pick` (`EvalError: \`inline\` is not allowed inside \`assume\``), but in a `sandbox` or
`expect` -- declare them before the proof. For the grammar declarations this isn't only about
looking proven: a notation used by a formula that survives the block gets locked in for good
wherever that formula is visible, so it was never actually scoped to the block in the first place
(§11.2). A `def` is allowed in a block: it is local to the block (see below).

An optional trailing string labels a `use`. The label
is shown on the `use` output line and on later references and error messages instead of a bare
line number. When the axiom contains declared named variables, normal output also shows the
stored schematic form in a `; schema:` comment. For example:

    var x, y, ⋆
    notation _⋆_ 70 70
    use x ⋆ y = y ⋆ x "comm"
    ; schema: $x $op $y = $y $op $x

Statement variables use `%` names, term and function variables use `$` names, and a symbolic
operator variable gets a readable name such as `$op`. These generated names are stable display
names; they are not declarations and are not written into saved Kurt source. `format source`
continues to show the input line exactly, without the generated annotation. Formula listings
(`use` with no arguments and `theory`) repeat the annotation. The label also
controls whether
`EXPR` is *exported* when this file is `load`ed elsewhere — see §8.2 —
unless it's marked `local`, in which case the label is still used for
display but the fact stays private to this file. `show`/`proof`/`qed` (§7)
and `def` follow the exact same rule: `def`'s label controls whether the
symbol it introduces is (indirectly) exportable, and a proved theorem's
`show` label carries forward to the final proved formula.

**Names of rules in the theories** (a convention; some rules keep other names, since a rename touches every proof that cites them):
`OPERATOR-PROPERTY` for a law of an operator (`add-identity`, `times-commutative`), `-refl`, `-sym`, `-trans` for a relation,
`-intro` and `-elim` for the rules of a connective, quantifier or structure (`and-intro`, `exists-elim`, `group-inverse-in`); words
joined by hyphens, in lower case, the theory's own prefix only where two theories have the same law (`complex-`).

Since a bare `%`/`$` schema variable in a `use`/`def` axiom means "for any
value of this symbol", it's easy to accidentally write an axiom that's far
stronger than intended — e.g. `use %A` literally asserts "every proposition
is true", and `use %A implies P` (with `%A` not reappearing anywhere in `P`)
makes `P` derivable completely unconditionally, since `%A` freely unifies
with anything. Kurt prints a `Warning:` to stderr (not an error — such an
axiom is occasionally written on purpose) when a `use`/`def` matches one of
these obvious shapes; see `doc/kurt-soundness.md` §6 for the full
explanation and its limits (it only catches a few syntactic patterns, not
every equivalent phrasing).

Operationally, `def` is `use` specialised to introducing exactly one **brand-new**
constant via an equation (`=`) or equivalence (`iff`) — the only two
top-level operators `def` accepts. Exactly one new symbol must appear on
the **left-hand side** (e.g. `def x = 18`, or `def $a ∩ $b = { $c ∈ $a | $c ∈
$b }` — infix notation puts the new operator between its arguments).
The left-hand side must be the new symbol itself or that symbol applied to
distinct variables, possibly curried. Defining a new symbol as an argument
of an existing operator is not supported: write `def injective($f) iff ...`,
not `def $f is injective iff ...`.

The new symbol must not occur on its own right-hand side, even through an
alias. It must not already have semantic declarations such as `calc`,
`flat`, `sym`, `chain`, or `binder`. Comma-separated definitions are checked
left to right: `def p iff true, q iff p` is allowed, but defining the same
symbol twice, or defining a symbol already used by an earlier entry, is
not. A rejected batch adds no definitions or declarations.

On the right-hand side, a symbol that wasn't
declared is introduced as on any line (§3.4: a constant, reported as
`const g ; added constant`; an error with `--strict`): `def r = g b` with a new `g`
only names the term `g b`, whatever `g` is, so the definition stays
conservative. A declared operator isn't new even before its first use, e.g.
the comma of `def q = ⟨b, b⟩`. The right-hand side has no variables besides
those of the left-hand side. A definition is safe (it can't make the theory contradictory)
only if `=` and `iff` have their usual meaning, so `def` requires them to
come from the theories that come with Kurt: `load equality` (for `=`) or
`load propositional` (for `iff`) first — an `iff` or `=` declared some other way is
rejected. Once those checks pass, the defining equation is stored as a fact and can be used for
rewriting and inference like a `use` axiom. Its provenance remains `def`, because the reason it is
safe to admit is different: the checked extension is conservative rather than an additional
mathematical assumption. Both `use` and `def`, called with no
arguments, print everything `use`d/`def`ined so far.

**`def` inside a block.** A `def` may also be written inside a `proof`, `assume`, `case`, `let` or
`pick` (also with `--strict`, it is conservative by its form). There it is local
to the block: the new symbol is a constant of the block, and the symbol and its defining fact are
gone when the block closes. The right side may mention the block's own constants -- a name for a
term about the `let` constant or the `pick` witness (with `calc on`, proofs/debug/def-in-a-block.kurt):

    show ∀ $a ∃ x (x > $a * $a)
    proof
        let a
            def w = a * a + 1             ; a name for a term about `a`
            0 < 1
            0 + a * a < 1 + a * a
            a * a < a * a + 1
            a * a < w
            ∃ x (x > a * a)               ; `w` is the witness
    qed

A local function, `def sq($y) = $y * $y + 3`, works the same way (its parameters are variables, as
at the top level). The result of the block -- its last line, made into `A ⇒ L`, `∀ x L`, or `L`
itself after `pick` -- must not mention the defined symbol (`ProofError: \`w\` is defined in this
block (line 4), so the result of the block can't mention it`): `let x` with `def k iff P x` as the
last line would otherwise give `∀ x (k iff P x)`, which makes `k` mean `P c` and `P d` at once. A
`def` at the top level is exported with its label as before; one in a block never is. After the
block the name is unknown again, and a later block may define it anew (`def t = 3` in one proof,
`def t = 4` in the next).

**`inline`: a definition applied while reading.** A `def` is a fact, and
using it is a step: from `x > 0` to `0 < x` takes a line, and inside a formula
a rewrite. When two notations should simply be the same, `inline` defines the
new symbol by what it is read as:

    inline $a > $b   iff  $b < $a          ; number.kurt (also `>=`)
    inline $a ≠ $b   iff  not ($a = $b)    ; equality.kurt
    inline $A ⊃ $B   iff  $B ⊂ $A          ; set.kurt (also `∉`)
    inline sq $x     =    $x * $x          ; a term

Each use of the symbol is read as the right side, with the arguments for the
variables, so it is in no stored term: `x > 0` *is* `0 < x`, a rule written
with `<` applies to a line written with `>`, and nothing is to be switched.
Kurt prints the stored term (`0 < x`). The checks are those of `def`: the left
side is a new symbol (used nowhere yet; its syntax, `notation _>_`, may be declared
before), alone or applied to distinct variables; the right side has only these
variables, not the symbol itself, and no binder (an argument could be captured
by it -- use `def` there). `=` for a term, `iff` for a formula. A parameter may
also be a tuple of variables, `inline child($x, $y) iff parent($y, $x)` (an
argument must then be a tuple of that length). `inline` without arguments lists
the inline definitions; they are exported with `load`.

**Why not every `def` is an `inline`.** `inline` is for notation: the same
thing written differently -- a converse relation (`>`, `⊃`, `child`), a negation
(`≠`, `∉`), a short abbreviation of a term. A `def` gives a concept a name that
one reasons with: `subspace(U)`, `even n`, `group(G, _⋆_, e, ι_)`, `orthogonal(x, y)`.
Inlined, such a name would disappear from every line and from Kurt's output
(which prints the stored term), the formulas would grow, the search would get
slower (more places where rules fit), and the step "by definition", which a
reader of a proof wants to see, would be gone. Most definitions also contain a
binder (`even n ⇔ ∃ k ...`), which `inline` refuses. So: `def` for what has a
name of its own in mathematics and theorems about it, `inline` for another way
to write the same thing (keywords/48-inline.kurt).

### 6.3 `todo`

    todo          ; admit the next step (a claim, or the goal at `qed`)
    todo EXPR      ; admit EXPR specifically, and add it to the theory

A joker: lets a proof continue (and the file still finish, with `Proof
almost checked: N todos.` instead of `Proof checked`, listing every
`todo`'s file and line) even though a step hasn't actually been justified.
Meant for iteratively developing a proof, or handing out a skeleton with
gaps left as exercises. A later step that uses an admitted line cites it as
`6 (todo)` -- also with `--all-errors`, where a line that fails is admitted
so that the check can go on.

#### 6.3.1 Definitions, axioms, admitted statements, and derived theorems

The way a formula enters the theory determines its status. Its label does not:

| Source form | Status | What Kurt checks |
|---|---|---|
| `def name = term` or `def predicate(...) iff formula` | conservative definitional extension | The syntactic conservativity conditions in §6.2. This extends the vocabulary without adding an assumption in the old vocabulary. |
| `use EXPR "label"` | axiom | `EXPR` is well formed and a statement. Its mathematical truth and consistency are assumed. This includes recursive or other defining axioms. |
| `todo EXPR` or a step admitted by `todo` | admitted/incomplete | Enough syntax and bookkeeping to continue checking. The file remains visibly unfinished. |
| `show EXPR "label"` followed by `proof` ... `qed` | derived theorem | Every proof step and the final goal. `show` merely announces the planned claim; the theorem enters the theory when `qed` succeeds. |
| `EXPR "label"` as an ordinary line | derived theorem | Kurt derives the line from facts already available, and its certificate is checked by the kernel. |

For example, all four labels below are only names; they do not override the admission form:

    def square($x) = $x * $x              "square-def"       ; definition
    use fact(0) = 1                        "factorial-def"    ; axiom
    todo P                                 "future-theorem"   ; admitted/incomplete
    P implies P                            "identity"         ; derived theorem, if the line checks

In particular, `use ... "something-def"` remains an axiom, and a proved theorem does not become
an axiom because its label says `axiom`. A label controls how a fact is referenced and, together
with the absence of `local`, whether it is exported by `load` (§8.2). It does not change the fact's
provenance. This distinction is important when auditing a theory: a checked proof establishes its
conclusion relative to the `use` axioms, defining axioms, calculator semantics, and any `todo`s on
which it depends.

### 6.4 `theory`

    theory              ; print every formula, at every open level
    theory OP            ; print only formulas whose top-level operator is OP

Read-only introspection; changes nothing.

### 6.5 `cert`

    cert 17             ; the certificates of line 17 of this file (or of the shell)
    cert 17, 18
    cert 12-15          ; the result of the block of lines 12 to 15 (`; 12-15 by impl-intro`)
    cert                ; those of the last line with a step

The comment after a checked line, e.g. `by forall-cond-elim(8, 9)`, is a short form of the
line's *certificate*: what the kernel checks again, on its own, for each step (see
`doc/kurt-soundness.md` §9). `cert` shows it in long form: the rule and how it is read (as a
fact, or as premise ⇒ conclusion), the values of its variables, the fresh variables for `∀`s,
the facts that match the premise -- or, for closing a block, the block and its last line. The
kernel checks every step; should it ever reject one that the search found (a bug in Kurt), that
is a `KernelError`, which stops the file and can't be caught by `expect`. Variables are shown with the names they were written with (`$a`, `%A`, `x`), numbered where
several of them have the same name (`$x1`, `$x2`). A line that failed has no certificate; a line
that closes blocks by dedenting also has the certificates of the closings. In a file, the output shows the line `cert ...` itself with its number, as every line,
and the certificates below it.

## 7. Goal-directed proof: `show` / `proof` / `qed`

    show EXPR              ; show EXPR "label"
    proof
        ...
    qed

`show` states a goal without proving it yet; it must always be followed
(immediately, or after other statements) by a matching `proof` — `proof`
refuses to open if there's no pending `show` on the current level. Inside
`proof`, you may write any number of intermediate steps, checked exactly
like top-level statements. Closing the block **re-derives the shown goal
from scratch**, using everything true at that point (not by comparing to
the block's literal last line) — so a block whose last explicit line looks
unrelated to the goal can still close successfully, as long as the goal
happens to already be derivable by then. If the goal can't be (re-)derived,
the block does not close: a `ProofError` at the `show` (where an editor
marks it), saying where the proof ends and what is missing -- ``the proof of
`A and C` (line 4) ends at line 7 without reaching its goal -- can not
derive `C` ``, whether `qed` or a dedent closed it.

`qed` is optional: dedenting alone already closes a `proof` block the same
way (§9 covers dedent-based closing in general). Writing `qed` additionally
checks that you really are closing a `proof` and not some other kind of
block, and documents where the proof ends; either way, `qed` must line up
with the indentation of the `proof`/`show` it's closing — dedenting is how
Kurt knows how many nested blocks to close, and a single `qed` can close
several at once this way. This is identical in a file and in the
interactive shell — see §9's introduction. The end of a file closes the
blocks still open like a dedent; a proof whose goal isn't reached there is a
`ProofError` at its `show`. A `qed` that isn't written is shown as a derived
line right after the last line of the proof (`qed ; 7a by or-intro(7)`;
in an editor, at that line).

## 8. Building the theory: hard-coded core vs. loaded theories

### 8.1 What's hard-coded (needs no `load`)

A pristine session starts with `minimal.kurt`'s worth of syntax (space,
comma -- `a, b, c` is one list, and `(a, b, c)` in round brackets a triple (§4.3) --, `(` `)`, `implies`, `and`, the constant `true`, the substitution
operator `sub` — `sub $x $a %A` is "`%A` with `$a` substituted for `$x`",
only allowed in `use`/`def` to write axiom schemas like "forall-elim" or
"equal-elim", and not nested (a rule about two variables is applied twice,
one variable at a time); where the search finds `$a` and `%A` for a given
formula, the hole `$x` is a subexpression -- a statement or a term --, and an
operator only if it yields a term: see "Where the hole of `sub` may be" below) already declared -- the quantifiers `forall`/`exists`
come with `load logic` (see below) --
plus these rules implemented directly in Python (not as `use` axioms you
could remove):

- **"top-intro"** — the bare symbol `true` is always provable.
- **"impl-elim"** (modus ponens) — given `A` and `A implies B` anywhere in
  the theory, `B` is derivable.
- **"and-intro"** — given `A` and `B` separately provable, `A and B` is
  derivable (and, symmetrically, a claimed conjunction is split into its
  conjuncts and each is derived separately).
- **"not-intro"**, automatically, as a side effect of closing an `assume`
  block (see §9.1) whose last derived line is literally `false` — this one
  isn't reachable as a standalone rule outside of that block-closing
  moment.
- **an `iff` as an implication** — a fact `A iff B` (e.g. from `def P iff
  ...`) is used directly as `A implies B` and as `B implies A`, without a
  rule -- for the symbol with the role `equivalence` (propositional.kurt's `iff`, see
  `builtin`, §10).
- **"case-elim"** — closing the `case` blocks of a disjunction (§9.1) gives
  the goal; it is justified by propositional.kurt's "or-elim", for any number of
  alternatives.
- **"chain-trans-R/S"** — the transitivity rules a `chain` declaration
  generates (§4.6).
- **"by calc"** — with `calc on`, a claim that computes to `true`, or to a
  fact, follows by the built-in calculator (§10).
- **forall-elim, effectively for free** (with `load logic`) — every formula
  ever added to the theory has any *outer* universal quantifier stripped and
  its bound variable replaced by a fresh, freely-unifiable internal variable
  (as if it had been written as a `$`-schema to begin with) — so `use forall
  x (A x)` already lets `A a` derive for a specific `a`, with no explicit
  `forall-elim` step needed. The same for "forall-intro" (closing a `let`
  block) and "exists-elim" (closing a `pick` block). `logic.kurt`'s `forall-elim` axiom
  still exists for the same reason a hard-coded rule sometimes also has a
  `use` equivalent lying around: explicit intermediate steps, and cases
  this automatic stripping doesn't reach (a `forall` that isn't the
  outermost operator of a stored formula). Only a `forall` *without* a
  condition is stripped: `∀ $x > 0 P($x)` stays as it is, and is used via
  logic.kurt's rules for conditions (§4.4).

**Where the hole of `sub` may be.** A rule like "equal-elim", `($a = $b) ∧ (sub $x $a %A) ⇒
(sub $x $b %A)`, rewrites a formula by cutting a hole `$x` into it. The hole is a part of the
formula that is a term or a statement, never an operator on its own. An operator is not an object
(§5.3), so no equation names one: `use f = g` for two function symbols (`arity f 1, g 1`) is a type
error, and an equation of their values rewrites `f a`, the hole being the term `f a`:

    load equality, logic
    const f, g, a
    arity f 1, g 1
    prop R
    arity R 1
    use ∀ x (f x = g x)
    use R (f a)
    R (g a)                     ; by equal-elim(6, 7)

An operator with a statement as its result (`=`, `∧`, or a predicate `P` with `prop P` and `arity P 1`) is, on its
own, neither a term nor a statement -- it becomes a statement only applied to its arguments. So
the hole is never the `=` of `c = c` (doc/kurt-soundness.md §8.40: cut there, "iff-subst" had
turned `R ((¬¬(=)) c c)` into `R (c = c)`), and a bare such operator where a statement is
required is a type error -- also an equivalence of two predicates:

    load propositional
    prop P, Q
    arity P 1, Q 1
    use P ⇔ Q                   ; TypeError: arg number 1 of `iff` must be a statement, but `P` is
                                ; an operator without its arguments -- apply it to its 1 argument, e.g. `P a`

State it for the arguments instead: `use ∀ x (P x ⇔ Q x)` (with `load logic`), and `P a` gives `Q a`.
A binder (`∀`, `∃`) is no hole either. An operator variable (`var ⋆` with `notation _⋆_`) is a
different thing: it matches an operator by itself, through the unifier (`⋆ := +`), not as a hole.

The quantifiers are declared in `logic.kurt`, which gives them their roles
(`builtin forall universal, exists existential`, §10): the engine strips,
closes `let` with, and opens `pick` from, only the binders with these roles.
So the core has no quantifiers: a file for propositional or modal logic
doesn't need them, a deep embedding may use the words for something else,
and without `load logic`, `let` (over terms) and `pick` say that they need it.

Notably, **"and-elim"** (splitting a proven `A and B` back into `A`) is
*not* hard-coded — you either state the specific instance yourself as a
`use` axiom, or `load propositional` for a general one. A general "restatement"
schema (`%A implies %A`) and a general "impl-intro" schema (`(%A implies
%B) implies (%A implies %B)`) are *also* not hard-coded, despite once
being drafted as if they were: a bare `A implies A` with nothing else
known does not derive from nothing. Prove a specific instance instead
(`show`/`proof`/`assume`/`qed`), or note that plain "restating" an
already-proven fact is covered anyway by "impl-elim"'s own premise-less-
implication case.

`minimal.kurt` is the core itself: Kurt reads its declarations when it starts,
before anything else, and freezes them (only the parse rule of `local` and the
internal marker of bound variables are made in `kurt.py`). It is never `load`ed --
`load minimal` is an error ("is the core, which every file starts with"). It deliberately declares no aliases:
`propositional.kurt` supplies `⊤`, `⇒`, `∧`, `∨`, and `¬`, and `logic.kurt` supplies `∀` and `∃`.

### 8.2 `load` and the theory library

    load NAME               ; load "path/to/name.kurt"
    load NAME1, NAME2, ...

`load` searches, in order: the loading file's own directory (or the
current directory, from the CLI/shell), then any `-p`/`--path` directory
given on the command line, then Kurt's own packaged theories
(`src/kurt/theories/`). The `.kurt` extension is added automatically if
missing. The packaged theories can't be shadowed: `load propositional` always loads
Kurt's own `propositional.kurt`, and a file `propositional.kurt` found earlier on the search
path is an error (rename it) — `def`, and the checks built on the packaged
theories, rely on their exact content. (A name with a directory, `load
./propositional` or `load lib/propositional`, is your own file, as written — not trusted, so
under `--strict` it may not `use` anything.) A text checked through the library (`check_text`, the
playground's editor) that is a theory of Kurt word for word is trusted as that theory, under any name.

The symbols declared by a *trusted* theory file — one that comes with Kurt,
or one found via `-p DIR` — are **frozen**: no other file can declare them
`flat` or `sym`, or put them into a `chain` in a way that
derives something new about them. E.g. `chain ≠` (which would make `≠`
transitive) is rejected, while `chain = lt` for a file's own relation `lt`
is fine: a frozen operator may be combined with the file's own operators
if the frozen ones come first (the chain's conclusions use the later
operator) and are already chained that way in their theory. A file that has *already finished* loading is not loaded again
(tracked via `get_load_level`, per level, inherited from parent levels) —
so `load propositional` twice in a row, or from two different files that both
depend on it, is a harmless no-op (logged as `already loaded, skipped`)
rather than a duplicate-axiom error. A
file that is still *in the middle* of loading (a genuine cycle: `a.kurt`
has `load "b.kurt"`, and `b.kurt` has `load "a.kurt"`) is tracked
separately and raises a clean `EvalError: circular \`load\`: ...` instead
of recursing forever. The end of a loaded file closes the blocks still open
in it, as a dedent does (§7, §9): an `assume`/`let`/`pick`/`case` gives its
result, a `sandbox` is discarded -- nothing half-open leaks into your file. A
`proof` whose goal isn't reached by then, or a `show` without a proof, fails
the whole `load`.

**Each file is checked on its own.** A loaded file is checked in a fresh
context, one level deep, inside an implicit `sandbox` of its own (which `break`
can't close and `summary` doesn't list; the main file is checked the same way):
the hard-coded core (§8.1) and the files it loads itself -- nothing
of the file that loads it, not its facts, declarations, or `calc on`. So a
library can't use a fact without loading the file it comes from, and the
order of two `load`s doesn't change what either of them proves. What the file
exports (below) is then added to the loading file. A symbol that both know
must mean the same there: its declarations may not contradict each other
(one side may have more, e.g. number.kurt binds `=` of equality.kurt to the
calculator), and if it is defined by a `def`, it must be the same `def` on
both sides -- a `def` is only conservative for a new symbol, so
`const f` / `use f = 1` here and `def f = 2` in the loaded file is an error.
A fact that two loaded files both pass on (from a file both of them load)
is added once.

**A `load` can make the file's own axioms contradict.** A loaded theory adds facts about symbols the
file may already use, and they hold for the file's earlier lines too: after `use false` and then
`load propositional`, the file's `false` is propositional.kurt's, so its "bottom-elim" proves any
statement from line 1. This is the same as loading first. The checks above only make sure that a
symbol means the same on both sides, not that the file's axioms and the theory's agree: the axioms
of a file are its own responsibility (`kurt --foundation` lists them).

**A symbol is declared by one file only.** The declarations of a symbol --
`notation`, `arity`, `binder`, `flat`, `sym` --
come from the one file that declares it; Kurt remembers which (it travels
with the exports). If two different files declare the same symbol, they
can't be loaded together, in either order, directly or through other files.
An operator is declared by its shape (§4.3): a file declares `_-_` or `-_`,
`_:_` or `_:_→_`, not the token `-` or `:`. So two files may share a token by
different shapes: lambda.kurt's `M : A` (`_:_`) and set.kurt's `f : A → B`
(`_:_→_`) are loaded together. After `:`, the argument is read with the power
of `_:_`; if `→` follows, the term is `f : A → B`, else `M : A`. Shapes that
can't be read in one way are refused when they meet: a different power before
the same first token, a shape that ends where another one goes on with an
argument (`_!` and `_!_`). (A fixed token inside one shape may be an operator of its own
in another: it ends a hole of its shape at its own depth only.)

    EvalError: `+` is declared in `number.kurt` and in `field.kurt` -- a symbol
    is declared by one file only, so these two can't be loaded together (see doc/kurt-ref.md `load`)

The reason: a theory's laws hold for everything written with its operators.
number.kurt says `$a * $b = $b * $a` for every `$a`, `$b`; a theory of
matrices that declares its own `·` or `+` must not get those laws. So:

- numbers (ℕ, ℤ, ℚ, ℝ): `load number` (or `natural`, `divisibility`, `interval`,
  `analysis`, which load it);
- linear algebra: a structure that declares its own operators, like
  `field.kurt`, `vectorspace.kurt` (and `proofs/mafi1/matrices.kurt`) -- not
  together with number.kurt;
- `group.kurt` takes its operation as an argument (`group(G, _⋆_, e, ι_)`),
  so it goes with either.

**A theory loads what it uses.** A file gets the symbols of the files that
its loaded files load, too: after `load natural`, `∀` (from logic.kurt) and
`+` (from number.kurt) are there. But a theory that relies on this breaks
when the file in between stops loading them. So a trusted theory -- one that
comes with Kurt, or one from a `-p` directory -- gets a note for a symbol of a
theory it doesn't load itself:

    ; note: `forall` comes from `logic.kurt`, which this file doesn't load itself --
    ; `load logic` makes it independent of what the other files load

The theories that come with Kurt load everything they use (a test checks
it). For a proof, this isn't noted -- `load number` and then `=` is fine --
but `kurt --deps` lists such symbols for any file (§1).

The same file reached twice (two files both load number.kurt) is one
declaration, not two. In one run of Kurt, a file is checked once and its exports
are reused, as long as neither it nor a file it loads changed; only the
file you check itself is always checked again (it prints its steps).

The packaged theories (`src/kurt/theories/`), and roughly what each adds,
declaring their own prerequisites via their own `load` lines:

| theory | adds | depends on |
|---|---|---|
| `propositional.kurt` | `or`, `not`, `iff`, `invimplies`, `false`; aliases `⊤`, `⇒`, `∧`, `∨`, `¬`; and-elim, or-intro/elim, iff-intro, iff-elim-forward/backward, not-intro/elim, bottom-intro/elim | (none — builds on the hard-coded core) |
| `equality.kurt` | `=`, `≠` (`a ≠ b` is read as `¬(a = b)`, `inline`); equal-intro/elim | `propositional` |
| `logic.kurt` | aliases `∀`/`∃`; forall-elim, exists-intro, the rules for quantifiers with a condition (§4.4), and rewriting under a quantifier ("forall-iff", "exists-iff": from `∀ x (A ⇔ B)`, `(∀ x A) ⇔ (∀ x B)`); the quantifiers `forall`/`exists` themselves, with their roles (§8.1); unique existence `∃! x P(x)` (`existsunique`, below); the description `the x P(x)` (§4.4) | `propositional`, `equality` |
| `set.kurt` | the sorts of the objects (§5.2): `sort set real` (every number is a set; an object of no sort is any object); Zermelo-Fraenkel-style (the words of its symbols: §4.7): `in`/`∈`, `⊂` (`A ⊃ B` read as `B ⊂ A`, `x ∉ A` as `¬(x ∈ A)`: `inline`), `∪`, `∩`, the difference `A ∖ B` ("in-setminus"), separation `{ x ∈ A \| ... }` (no rule for an unrestricted `{ x \| ... }`, which would allow Russell's paradox; "separation-in": an element of a part of `A` is in `A`), sets by their elements `{a, b}` ("singleton", and generated rules, §10), `∅` (also `{}`), `Pow`, ordered pairs and tuples (`(a, b)`, "pair-eq", `fst`, `snd`; a triple is a pair, `(a, b, c) = (a, (b, c))`, "triple"), Cartesian products `A × B` (right associative: `A × B × C` is `A × (B × C)`, so `(a, b, c) ∈ A × B × C` by "triple" and "product" twice, and a mapping on `A × B × C` takes `f(a, b, c)`), mappings as sets of pairs (`f : A → B`, read as `f ∈ map A B`: `f ⊂ A × B` with one pair `(a, f a)` for each `a ∈ A`; `:` and `→` only in this shape, §4.3), "apply", "apply-in", "function-extensionality", the composition `g ∘ f` of any two sets of pairs (`compose`, "in-compose", "compose-pairs": axioms, theorems in Lean; "compose-mapping", "compose-apply"), and two axioms defined but not assumed, `AC` and the schema `replacement(%F)` (`use AC`, `use replacement(%F)`, §6) | `propositional`, `equality`, `logic` |
| `number.kurt` | arithmetic (`^`: "pow-two" `$a ^ 2 = $a * $a` for every base, the other exponent laws for a positive one); the order (`<`, `<=`; `>`, `>=` are read as them, `inline`); its symbols are numbers (`default real`); theorems proved from its rules: "squares-non-negative" (`x * x >= 0`), the binomial formulas "binomial-plus" (`(a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2`), "binomial-minus", "binomial-product" (`(a + b) * (a - b) = a ^ 2 - b ^ 2`), and "two-times" (`2 * x = x + x`); the sets of numbers `Real` (`ℝ`, with "ext-real": two sets of numbers with the same numbers are equal), `Int` (`ℤ`) and `Rat` (`ℚ`), closed under the operations | `equality`, `logic`, `set` |
| `natural.kurt` | natural numbers (`set Nat`, `ℕ`), induction (for a variable that is a number: `default real`); `0 <= n`, the predecessor, no number between n and n + 1, the well-ordering principle (proven from induction); `Nat ⊂ Real`, an integer is a natural number or the negative of one, a positive integer is a natural number, the rational numbers as fractions m / n ("rat-def", "rat-pos", "frac-cancel") | `set`, `number`, `logic` |
| `divisibility.kurt` | `even` and `odd` (every natural number is one of them, none both), the divisibility `a divides b` (also `a | b`), `coprime`; "lowest-terms": a positive rational is m / n with coprime natural numbers m, n (proven from the well-ordering) | `natural` |
| `interval.kurt` | the numbers between two numbers, `Icc a b` (`a ≤ x ≤ b`), `Ico a b`, `Ioc a b`, `Ioo a b` (Mathlib's names; each a subset of `Real`), and the progressions `{a, ..., c}`, `{a, b, ...}` ("range", "progression", ...) | `natural` |
| `complex.kurt` | complex numbers: the sort `complex` (`real ⊂ complex ⊂ set`), `+ - * / ^` overloaded on `real` and `complex` (§5.2: the least sort of a term; `<` stays on `real`; `^` with the laws for a natural-number exponent, "complex-pow-succ"), the unit `i` (`builtin i imaginary`: `calc on` computes exactly with Gaussian rationals, `i * i` is `-1`, `(1 + i) ^ 2` is `2 * i`), the set `Complex` (`ℂ`, `\C`), the laws of a field for every complex number ("complex-distrib-add", ...), `re`, `im`, `conj`, the modulus `cabs` (not `abs`: a result of another sort than the argument is stage 2 of overloading) with their laws; `kurt --lean` with Mathlib's `ℂ`, every rule proved there | `number`, `natural` |
| `group.kurt` | groups: `group(G, _⋆_, e, ι_)` defined by `closed`, `associative`, `identity`, `inverse`; rules for single steps ("group-associative", "group-right-inverse", ...); theorems: the identity and the inverse are unique, `ι (ι a) = a`. Also `abelian(G, _⋆_)` and `abeliangroup(G, _⋆_, e, ι_)` (`group` and `abelian` together), with "abeliangroup-commute". `⋆` (`star`) and `ι` (`iota`) are operator variables, so it all holds for any group, e.g. `group(R, _+_, 0, -_)` | `set` |
| `finite.kurt` | finite sets: `injective`, `surjective`, `bijection(f, A, B)` (set.kurt's mappings), their composition set.kurt's `g ∘ f`, the numbers below n `below(n)` = {0, ..., n - 1}, `hassize(A, n)` (A has n elements: a bijection from `below(n)` onto A), `finite(A)` and `size(A)` (the n with `hassize(A, n)`, logic.kurt's `the`; "size-of"); theorems: ∅ has 0 elements, `{a}` 1, adding a new element adds one, removing one removes one, the number is unique, a bijection keeps it, disjoint unions add up (and differences), a subset has at most as many, subsets, unions and bijective images of finite sets are finite. One axiom, "nat-number" (an element of `Nat` is a number) | `set`, `natural`, `interval` |
| `field.kurt` | a field `K` with `+`, `·`, `-`, `inv`, `0`, `1` (`+` flat and sym, `·` flat): every axiom for the elements of `K` (`$a ∈ K`), the (K1)-(K9) of the mafi1 lecture with English names ("plus-commutative", "distributive", ...); theorems: the identities and inverses are unique, `0 · λ = 0`, no zero divisors, `x² = 1` only for `±1`; subtraction `λ - μ` with "minus-def", "minus-minus", "minus-of-plus", "minus-of-minus"; "zero-plus", "times-one", "minus-distributive" (`λa − μa = (λ − μ)a`), "difference-nonzero" (`a ≠ b ⇒ a − b ≠ 0`), "product-one-nonzero" (`a · b = 1 ⇒ a ≠ 0`). Its own `+`: not together with number.kurt | `set` |
| `vectorspace.kurt` | vector spaces over `K`: `vectorspace($V)`, the (V1)-(V8) for the elements of `$V`; `+`, `·`, `-`, `0` shared with the scalars; theorems: the zero vector and the inverse are unique, `0 · x = 0`, `(-1) · x = - x` | `field` |
| `matrix.kurt` | vectors and matrices as literals (`[1, 2]`, `[[1, 2], [3, 4]]`, one row per line), computed exactly with `calc on`: `+`, `-`, `·`, `transpose`, `det`, `=`, `≠` (and `/` of numbers). Its own `+`: not together with number.kurt | `equality` |
| `analysis.kurt` | subtraction for ε/2 arguments ("sub-def": `a - b = a + (-b)`, "sub-split", "sub-add", "sub-mul", "sub-zero", "double", "halves", "le-mul-nonneg"), `abs`, finite sums `sum i (a, b) T`, `max`/`min` and `sup`/`inf` of `T` over the `v` with a condition, `argmax`/`argmin` over a set (*some* place of the maximum, `argmax $v ∈ A T`), limits `lim v a T` (also with a condition, `lim $v > 0 0 T`) by ε and δ; only introduction rules, since these functions give a value also where the maximum, supremum, or limit doesn't exist; `tends v a L T` ("T tends to L for v → a": the limit exists), "tends-def", "tends-lim", "tends-unique" and the limit laws ("tends-add", "tends-mul", ...) | `natural` |
| `continuity.kurt` | only the definitions of `cont x a T`, `diff x a T`, `deriv x a T` by ε and δ ("cont-def", "diff-def", "deriv-intro"), which derivative.kurt loads -- without the rules, a proof goes through ε and δ; "cont-tends": continuity by `tends` | `analysis` |
| `sequences.kurt` | sequences and series: `converges n L T` (by ε and N), its value `lim n ∈ Nat ∞ T` (analysis.kurt's `lim`, its point widened to `ereal`; "converges-lim"), "converges-unique", the limit laws, "archimedes"; `series i a T` (the limit of the partial sums, "series-def", "series-intro"), the geometric series ("geometric"); the limits ∞ and -∞ (sort `ereal`, the set `EReal`, ℝ̄): `converges n ∞ T` ("converges-infinity", "converges-minus-infinity"), "infinity-no-limit", ∞ and -∞ are no numbers ("infinity-not-real") | `analysis` |
| `derivative.kurt` | continuity `cont x a T`, differentiability `diff x a T` and the derivative `deriv x a T` (of `T` in `x` at `a`), defined by ε and δ in continuity.kurt ("cont-def", "diff-def", "deriv-intro"); the rules of differentiation (constant, `x`, sum, difference, constant factor, product, quotient, natural powers, chain rule), each with the differentiability it needs; differentiable implies continuous; Fermat ("deriv-max", "deriv-min"), the mean value theorem | `continuity` |
| `integral.kurt` | the Riemann integral `integral x (a, b) T` and `integrable x (a, b) T`: its value as the limit of Riemann sums (for an integrable `T`), continuous functions are integrable; linearity, constants, splitting the interval, `(b, a)`, monotonicity; the fundamental theorem of calculus, both parts ("ftc-diff", "ftc-deriv", "ftc") | `derivative` |
| `modal.kurt` | classical normal modal logic T: formulas are terms built with `→`, `⇔`, `∧`, `∨`, `¬`, `□`, `◇`, `⊥`; `⊢ A` says that A is a theorem, `empty ⊢ A` the same with an empty list of assumptions; the propositional rules for theorems, K, T, duality, distribution, modus ponens, and necessitation | (none) |
| `lambda.kurt` | simply typed lambda calculus: complete syntax-directed typing for a de Bruijn representation, readable named binders `λ`, compatible beta reduction `↦`, and call-by-value evaluation `⇝` | (none) |

`modal.kurt` is the packaged modal theory. A modal formula is a Kurt
term, not a statement, so its metavariable is `$A`; object connectives such as `→`, `∧`, and `□` only construct
such terms. The
judgment `⊢ $A`, a statement, says that the term is an object-level theorem. Therefore necessitation is the
ordinary Kurt schema `(⊢ $A) implies (⊢ □$A)`, while object modus ponens has the two Kurt premises
`⊢ $A` and `⊢ ($A → $B)`. The turnstile is declared both prefix and infix: prefix `⊢ A` means
theoremhood, binary `G ⊢ A` means derivability from a represented context, and two explicit rules
identify prefix theoremhood with `empty ⊢ A`. `proofs/logic-encodings/` contains a small sequent
calculus, an ordered-resource experiment without exchange, weakening, or contraction, simple type
theory (`hol.kurt`) and second-order logic (`second-order-leibniz.kurt`).

`modal.kurt` declares the optional sort `formula` for the formulas of modal logic, so a modal
formula can't be written as a claim by itself (`use □P → P` is an error) -- a claim is `⊢ A`,
"A is a theorem". The theory owns `∧`, `∨`, `¬`, `⇔` and `→` as its formula constructors, so it
cannot be loaded together with `propositional.kurt` ("`¬` is declared in `modal.kurt` and in
`propositional.kurt`") or any theory that loads it, nor with `lambda.kurt` (both declare `⊢`),
without future namespaces.

Necessitation is sound because a modal formula is a term: as a schema over statements,
`%A implies □%A` would also apply below an assumption. The core declares no aliases (§8.1), so
`modal.kurt` can own the symbols `∧`, `∨`, and `¬` as formula constructors.

`lambda.kurt` is another deep embedding. Its `type`, `term`, `index`, `ctx`, and `typing` sorts reject
malformed typing judgments before proof search. De Bruijn terms `at zero`, `at (succ zero)`, and
`abs A M` give complete variable, weakening, abstraction, and application rules using explicit
contexts. Those judgments have the conventional surface `Γ ⊢ M : A`; the prefix form
`has Γ M A` has the same rules. The theory also provides readable named terms:
`λ` is a real Kurt binder, so
alpha-equivalent terms match, and its `beta` rule uses `sub` for capture-avoiding substitution.
Compatible application rules give weak beta reduction `↦`; `⇝` is a deterministic left-to-right
call-by-value relation with explicit values. The executable examples include a concrete
preservation instance and a finite confluence diamond. General preservation and Church–Rosser
need induction over encoded derivations (and a substitution lemma or parallel reduction), which
the current first-order theory does not supply automatically.
Pure Kurt currently expresses several sound named typing conveniences rather than the full named
hypothetical-context abstraction rule; the de Bruijn representation supplies the general rule
without extending the language. See `tutorial/27-type-and-reduce-lambda-terms.kurt`.
lambda.kurt is loaded together with set.kurt: its `M : A` is the shape `_:_`, set.kurt's `f : A → B`
the shape `_:_→_` (above). It is not loaded with modal.kurt: both declare `⊢`.

`load` with no arguments lists every file loaded so far, level by level.

#### What gets exported

Not everything a loaded file declares becomes visible to whoever loads it. In short:

| A `load` brings | Stays in the file that wrote it |
|---|---|
| its facts (`use`, `def`, proved theorems) that carry a label not marked `local` | a fact without a label, or labelled `local` |
| the symbols those facts mention, with everything known about each: fixity, arity and shape, `prop` places, sorts, `binder`, `flat`, `sym`, `alias`, `tex`, `lean` | a symbol that only local facts mention and the file doesn't declare at its top level (its name is free again for the loader) |
| the symbols the file declares at its top level without `local` (`const`, `prop`, `notation`, `arity`, `binder`, `flat`, `sym`, `alias`, `chain`, a sort's signature): its vocabulary | a declaration with `local` at its end (`const helper local`), a declaration inside a block |
| the symbols bound to the calculator (`builtin`), `inline`, `tex` and `lean` symbols | `var` (a loaded `var n` never makes the loader's `n` a variable; the exported schemas arrive with internal variables) |
| its sorts, subsorts and the sorts of the elements of its sets; its chains whose relations are all exported; its open `todo`s | the constants Kurt added at a first use (`; added constant`), `calc on`, `default` |
| | a `def` written inside a block (§6.2): it is local to the block |

An exported fact that needs a symbol declared `local`, or a `local` definition, is an error when the file is
loaded (drop the `local`, or mark the fact `local` too). The details:

A `use`/`def` axiom or a proved (`show`/`proof`/`qed`) theorem is
**exported** exactly when it carries a label and that label isn't marked
`local` (§6.2) — an unlabelled fact, or one labelled `EXPR local "..."`,
stays entirely inside the file that wrote it. A symbol is exported when an
exported fact mentions it, or when the file declares it at its top level:
a declaration written out there (`const`, `prop`, `infix`, `prefix`,
`postfix`, `brackets`, `arity`, `binder`, `flat`, `sym`, `chain`, `alias`,
`tex`, `lean`, a sort's signature) is the file's vocabulary. Either way, all that is
known about the symbol travels along (its arity and shape, fixity, statement
places, `tex`, `lean`, ...), so it can still be parsed and type-checked
downstream. Not exported are: a declaration with `local` at its end
(`const helper local`, `prop Q, R local` -- for the whole line), a
declaration inside a block, `var` (a loaded `var x` would make the loader's
`x` a variable), and the constants Kurt adds by itself at a symbol's first
use (`; added constant`). So a symbol that only ever appears in local facts
and isn't declared at the top level (or only with `local`) is invisible
from outside, freeing up its name for something else entirely unrelated in
whatever file loads this one; a symbol that an exported fact needs but that
is declared `local` is an error (drop the `local`, or mark the fact `local`
too). (Before 0.9, a declaration alone exported nothing.) A symbol bound to the calculator (`builtin _+_ add`, §10) is exported too, even
without a fact that mentions it: the binding is an axiom about it (`1 + 1 =
2`, ...) -- e.g. matrix.kurt's literals `[ ]`, `det`, `transpose`. An
alias (`alias`) travels automatically with whatever symbol it names, since
an alias never itself appears written out in a formula — axioms are always
written with the canonical name.

This makes `def`'s two halves — the new symbol, and the fact defining what
it means — travel together when exported. If a `def` is marked `local` but
some *other*, exported fact in the same file still needs that symbol, the
file fails to load with a clear error naming the symbol, rather than
silently promoting the `local` marking away or silently leaving the symbol
meaningless downstream.

The `var` declaration itself is file-local regardless of labelling. Before a formula is stored,
however, each of its declared free variables is replaced in the formula's proof representation
by a fresh internal schema variable. Its local inferred type does not occupy the printed name in
the loading file. Therefore a labelled exported formula remains schematic:
`var p, q` followed by `use p and q "pq"` can match `A and B` after `load`, even if the loading
file uses the printed names `p` and `q` as constants. This also applies to variables in function,
infix, prefix and postfix operator position. Parser-facing declarations such as `arity f 1` and
`notation _⋆_ 70 70` still travel so the notation remains writable, but the variable role does not.
The original expression is retained for source and normal display; generated internal names
never become part of Kurt source. Normal output makes this conversion visible beside the
original `use` as `; schema: ...` (§6.2), using stable `$`/`%` names instead of the internal fresh
names.

Example:

    ; helper.kurt
    load propositional
    prop P
    prop Q local                     ; the declaration stays inside helper.kurt
    use P            "exported"      ; travels to whoever loads helper.kurt
    use Q            local "hidden"  ; stays inside helper.kurt
    def R iff P      "also exported" ; R travels too, since it's labelled

    ; main.kurt
    load helper
    P                 ; fine -- P was exported
    R                 ; fine -- R (and its definition) was exported
    Q                 ; ProofError: can not derive `Q` -- never exported, so as far as
                      ; main.kurt is concerned `Q` is just a fresh symbol with no axiom
                      ; behind it (§3.4), not literally an "unknown symbol" error

#### `save`: keep a shell session as a file

    save path/to/file.kurt        ; the quotes are optional, as for `load` (needed for a name with spaces)

Writes the input lines that were accepted so far to `path` (relative to the current working
directory): in the shell, the session without the lines that failed, and without the ones that
only show something (`theory`, `cert`, `help`, a declaration without arguments, ...); in a file,
its lines so far. The result is ordinary Kurt source, which proves its results again when it is
checked, and gets its certificates in a `.kurtc` then (§1) -- nothing is taken over as an axiom.
`save` needs all blocks closed and no pending `show`, since otherwise the saved file wouldn't
load. `load` lines are kept as typed, so a saved file finds its theories as the session did
(e.g. relative to the working directory). The name must end with `.kurt` and not be the name of
a theory that comes with Kurt, and `save` works neither with `--strict` nor in a loaded file --
it writes the checked file's (or the shell's) own lines, nothing else.

## 9. Blocks and natural deduction

Every open `proof`/`assume`/`case`/`let`/`pick`/`sandbox`/`expect` pushes a
new **level** onto the knowledge base. `summary` prints where the proof is:
the open blocks with what opened them (`; open: case A`), the claims of open
`show`s still to prove, the latest facts, and what could come next -- the same
view that `breakpoint` and `kurt -i` show after stopping (§10), and that the
playground and the editors use. `syntax` and `theory` have a different job: they inspect declarations and facts
(§4.8, §4.9). A
block's own `const`/`var` declarations and any axioms `use`d inside it
disappear again once the block closes; only the formula the block's
closing produces survives, on the *parent* level.

**Indentation drives block closing, identically whether you're reading a
file or typing/pasting into the interactive shell.** Dedenting — writing
(or, in the shell, typing) a line less indented than the block's content —
closes as many levels as the drop in indentation implies, applying
whatever each level's closing rule is (`impl-intro`, `forall-intro`, ...,
below). There is no separate "shell mode" for this: the interactive shell
reads real leading whitespace exactly like a file does, so pasting file
content into `kurt -i` behaves the same as running it as a file. To help
with typing, the shell (at a terminal) starts each line with the indentation
of the current block, one level (four spaces) deeper after a line that opens a
block; a backspace over the indentation dedents by one level. The shell edits
its lines itself, the same on macOS, Linux and Windows (no `readline`): ←/→,
Home/End, Delete, Ctrl-A/E/K/U/W, the history with ↑/↓ (kept in
`~/.kurt_history`), Ctrl-R to search it, Tab (below), Ctrl-C drops the line,
Ctrl-D on an empty line ends the shell; a long line wraps, and pasted lines
are read one after the other. Not at a terminal (a pipe), it reads plain
lines. Two
keywords remain as *optional* alternatives to dedenting, and work
identically in files and the shell: `qed` (§7 — still needs a real dedent,
but also checks you're closing a `proof`) and `break` (§9.5 — needs no
dedent at all, and is the only way to close a `sandbox` other than
dedenting past it).

**Running a file itself already starts one level deep, inside an implicit
`sandbox`** (the same mechanism `load` uses, see §8.2); `summary` doesn't
list that one.

### 9.1 `assume` and `case`

    assume EXPR
        ...
    (closes by dedenting, or `qed`/`break`)

Opens a block that adds `EXPR` as a local axiom; for a conjunction `A ∧ B`,
its parts are facts too, shown as derived lines `6a A`, `6b B` ("and-elim";
also for `case` and `pick ... with A ∧ B`). Closing it derives
"impl-intro": whatever you proved last inside the block becomes `EXPR
implies <that>`, on the parent level. If the last thing derived inside the
block was literally `false`, closing *additionally* derives `not EXPR` via
"not-intro" (both formulas are added). Inside the block, the free variables
of `EXPR` are *fixed*: in `assume P $x`, `$x` is one arbitrary object, the
same in every line of the block -- so `P $x` follows, but not `P $y`. Closing
the block generalizes again: `P $x implies ...` holds for every `$x`. `case` closes like
`assume`: a sequence of `case`s produces one `EXPR implies <goal>` for every branch. On the final
explicit goal, Kurt looks for a flat `or` fact and exactly one such implication for every
alternative. This shortcut is available only when the theory contains the general binary
`or-elim` schema; it does not assign a built-in meaning to an operator merely named `or`. A
dedicated `case-elim` certificate records that rule and the finite list, and the independent
kernel checks both. This works for any number of alternatives without generating a schematic
n-premise rule or searching a Cartesian product of facts. The disjunction itself must already be
derivable/`use`d, and every branch must have the same goal. Forgetting a branch, the disjunction
fact, or the final explicit claim is the most common way a `case` proof silently doesn't finish — it fails with an
ordinary "can not derive" on that final line, not a `case`-specific error.

The running time of `case` (measured with `scripts/bench_case.py`): the final `case-elim` step itself is cheap and grows about
quadratically with the number n of alternatives -- about 50 ms for n = 128 -- and it is always
`case-elim`, never a combination the general search finds. The blocks are ordinary lines,
though: if every block derives the goal with one of n rules that all have the goal as their
conclusion, each block's search tries all of them, and the whole proof grows about cubically
(about 0.2 s for n = 16, 5 s for n = 64, 40 s for n = 128 on a slow machine). For proofs with a
handful of cases this doesn't matter. For very many cases, implications that name their case
(`A3 implies G`, stated or proven) are fast: then `case-elim` uses them directly, without
blocks (0.4 s for n = 128).

### 9.2 `let`

    let SYMBOL             ; or a comma-separated list: let x, y, z
    let CONDITION           ; e.g. let x>0
    let SYMBOL with CONDITION   ; the same, naming the constant, e.g. let x with P(x)
        ...

Introduces one or more brand-new constants (each must not already be a
declared constant, nor fixed by an enclosing `assume`; a `$` or `%` name is refused:
the free `$`-variables of a claim need no `let`, they are one arbitrary object in its proof). A condition (`let x>0`) also `use`s the condition as a
local axiom, in one step. Closing the block derives "forall-intro": the
last thing proven inside becomes universally quantified over each new
constant, in reverse declaration order, skipping any that turn out to be
statement variables. `let x with C` is `let C`, with the constant named: it
is rejected if `C` is about another symbol.

`let` and `pick` take their conditions the same way, but they are opposite
rules: `let` *assumes* the condition for an arbitrary `x` and gives "for all
x" (∀-introduction); `pick` needs a known `∃` and gives a witness
(∃-elimination). A `pick` without a matching `∃` says so, and suggests `let`.

### 9.3 `pick`

    pick SYMBOL with FACT
    pick FACT              ; the same, with the SYMBOL that FACT is about, e.g. pick c > 0
        ...

Requires some already-known formula `exists $x P` in the theory such that
substituting the new `SYMBOL` for `$x` in `P` gives exactly `FACT` -- or one
that follows in one step, which Kurt then shows as a derived line `13a` before
the `pick` (e.g. from `P(c)` and a rule `P($x) ⇒ ∃ y (Q y)`, `pick b with Q(b)`
derives `∃ b (Q b)` first). The reason of the `pick` line names the fact it picks from
(``... new constant `b`, by 13a``), and the closing line cites it (`exists-elim(13a)`). If found, it opens a block with `SYMBOL` as a new constant and `FACT` as a local
axiom. Closing the block derives "exists-elim": the last formula proven
inside must not mention `SYMBOL` (checked, and also not mention any other
constant introduced on the block's own level) — with that check passed, it
becomes the block's result on the parent level, without any reference to
the witness.

From an existential with a condition, `exists $x > 0 P($x)` (§4.4), `FACT` is the condition and
the body for the witness: `pick c with c > 0 ∧ P c` -- as logic.kurt's "exists-cond-def" says,
`∃ (sub $x $v %C) %P` is `∃ $w ((sub $x $w %C) ∧ (sub $v $w %P))`, so no detour through that
rule is needed.

Several witnesses at once: `pick x, y, z with F` is `pick x with ∃ y ∃ z F`, `pick y with ∃ z F`
and `pick z with F`, one inside the other -- three blocks, but the lines indent once, and a
dedent closes all three (the existential `∃ x ∃ y ∃ z F`, or one step to it, must be known).
The names are distinct, and only the last carries `with F`. A `break` gives up all the blocks
the `pick` line opened (they share one indentation), not only the innermost.

The formula side has the same list: `∃ x, y, z P` is `∃ x ∃ y ∃ z P`, and `∀ x, y P` is `∀ x ∀ y P` (the parser
writes the binder once for each name, for the binders that are `nested`, §4.4; proofs/debug/exists-several-variables.kurt). Each name can have
its own condition, `∀ x > 0, y > 0 P` (`∀ x > 0 ∀ y > 0 P`); a condition after a list of plain names
belongs to one variable, so `∃ x, y > 0 P` is a `ParseError` (write `∃ x, y > 0 P` as `∃ x > 0, y > 0 P` or `∃ x ∃ y > 0 P`). Only the
two quantifiers take a list, not `sum`, `lim`, ... (their body or range is not repeatable).

`SYMBOL` must be a bare new-or-existing name, unlike `let`'s otherwise
similar `let SYMBOL` / `let SYMBOL>0` (§9.2) — a `pick`ed witness can never
carry an extra condition of its own the way a `let`-bound one can: `let`'s
condition becomes an assumption that gets quantified away when the block
closes, but a `pick`ed witness is existential, so an unearned extra
condition on it would just be an unproven fact about a specific value, not
a sound derivation. `pick x>0 with FACT` is therefore rejected outright
(`EvalError`) rather than silently accepted or silently ignored; the
witness's only property comes from `FACT` itself. Without `with`, as in
`pick c > 0`, the whole line is the `FACT` (as `let c > 0` is the condition),
and the witness is the one new symbol it is about.

### 9.4 `sandbox`

    sandbox
        ...
    (closes by dedenting, discarding everything inside -- or by `break`, immediately)

A scratch block: everything inside is discarded by default, never merged
into the surrounding theory, whether it closes by dedenting (§9's
introduction) or by `break` (§9.5) right away. The end of the file closes
a `sandbox` still open there like a dedent, discarding its content
(`sandbox ; 5-7 closed, its content is discarded`).

### 9.5 `break`

    break     ; discard the current block immediately, without proving anything

`break` closes the current block right away, discarding it — no
`impl-intro`, `forall-intro`, etc., nothing is added anywhere — without
needing to dedent past it first. Works identically in a file or the
interactive shell, and on any open block: it gives up the innermost open
thing. Breaking out of a `proof` gives up only that attempt: the `show` it
was trying to prove stays open, and a new `proof` can follow. Right after a
`show`, or after the `break` of its `proof`, no block is open for the claim,
so `break` withdraws the claim itself — `break`, `break` gives up a proof
completely. A withdrawn claim is still to do: the file ends with "Proof
almost checked" and the claim among its `todo`s (it is not complete, for
`--json` and the grader). A claim that is neither proved nor withdrawn is an
error at the end of the file ("has no proof"). (Before 0.9, the first `break`
withdrew the claim too.)

`break` can't close the file's own implicit top-level scope (§8.2, §9's
introduction) — there is no real, user-written block there to close, so it
raises a clean error rather than doing anything to it.

### 9.6 `expect`

    expect "KIND"
        ...
    expect "KIND" "TEXT"
        ...

Opens a block whose content is *expected to raise* an error of the given
`KIND` (and, with `TEXT`, whose message contains `TEXT`). The kinds, each
for one stage of reading and checking a line:

| kind | when |
|---|---|
| `ScanError` | a symbol can't be scanned (an unknown character, a number with too many digits) |
| `ParseError` | the line can't be read: brackets, indentation, a chain's continuation, an incomplete expression |
| `EvalError` | the line is readable, but the statement isn't allowed: wrong arguments of a keyword, conflicting declarations, `load` problems, a claim that isn't a statement |
| `TypeError` | sorts, the arguments of `sub`, the variable or condition of a binder |
| `ProofError` | a claim can't be derived, a block can't close as it should |

(Every `KurtException` carries its `.kind`, see `KurtException.KNOWN_KINDS`
in `kurt.py`.) If something inside the block
raises exactly that kind, the whole block (including anything it did) is
discarded and checking simply continues with the next statement, the same
way `break` discards a `sandbox`. If the block closes normally with nothing
having raised, *that itself* is the failure
(`` ExpectationError: this `expect "KIND"` block finished without raising a `KIND` ``); if something
raises but of the *wrong* kind, that's also a failure, reported with both
kinds shown.

This exists so a proof file (or a lesson, see `keywords/16-expect.kurt`) can
demonstrate a mistake and have Kurt itself confirm it still fails the
expected way, rather than relying on a comment nobody re-checks, or on a
separate test harness matching exact (and therefore fragile) error text.

The expected error may come from anywhere inside the block: from a
statement directly inside it, from inside a nested block (`assume`,
`proof`, another `expect`, ...), or while such a nested block closes (a
failing `qed`, or the dedent that closes a `let`/`pick`/`proof`). In the
last case the line that triggered the dedent is already outside the
`expect` block, so it is still evaluated afterwards. Any lines of the
block after the one that raised the error are skipped. Since the content
of an `expect` block is always discarded, `use` is allowed inside it (see
§6.2). A second string is a text that the error message must contain:
`expect "ProofError" "can not derive"` (a string can't contain `"`). A
`break` inside `expect` closes the `expect` block itself; an error that only
a whole file can make (a proof still unfinished at its end, a `show`
without a proof, `break` at its top level, ...) is checked by `expect` around a `load` of such a file (see
`tests/how-to-write-test-proofs.md`).

## 10. Session toggles and output

    format sexpr | normal | source     ; stored tree, readable normal form, or source spelling
    hint on | off                  ; in the shell: before each prompt, what could come next
    calc on             ; from here to the end of the file, a step may follow by computing with numbers
                        ; (the symbols bound with `builtin`) -- once, at the top level, see below

Each, called with no argument, reports its current setting instead of
changing it (`format` also names the other options).

`format normal` is the default readable form (the line echoed as written, with its stored form in the facts it prints later);
`format sexpr` exposes the exact expression tree. `format source` replays the input spelling
saved on a stored formula (aliases, parentheses and operand order included); an expression that
was generated internally and has no independent source spelling uses normal formatting. Editors
should use structured API/LSP data when they need positions rather than parsing any display.

**What `calc` computes** is said by the theories: they bind their symbols to
Kurt's built-in calculator, whose operations are `add`, `subtract`, `negate`,
`multiply`, `divide`, `power` (and `transpose`, `determinant` for matrices, below) and the comparisons `eq`, `ne`, `lt`, `le`, `gt`,
`ge`. number.kurt does

    builtin _+_ add, _-_ subtract, -_ negate, _*_ multiply, _/_ divide, _^_ power
    builtin _=_ eq, _<_ lt, _<=_ le

(`>`, `>=` and `≠` are read as `<`, `<=` and `¬(… = …)`, `inline` §6.2; the
negation of a computed comparison holds by calc, `¬(2 = 3)`)

and a symbol that isn't bound is never computed. The calculator checks steps, not axioms: it
does not refuse `use 2 = 3`, it contradicts it (§6.2). Sets of numbers, too: the
calculator knows `naturals`, `integers` and `rationals`, natural.kurt does
`builtin Nat naturals` (number.kurt likewise for `Int` and
`Rat`), and set.kurt `builtin _in_ element`; then `calc on` proves `3 ∈ Nat` and
`-3 ∈ Int`, but not `-3 ∈ Nat`. complex.kurt binds `i` to `imaginary`: an expression of numbers, `i` and the operations is
computed exactly with rational real and imaginary parts, `calc on` proves `(1 + 2 * i) * (3 - i) = 5 + 5 * i`, `i * i = -1`, `(1 + i) ^ 2 = 2 * i` (a power with a natural-number exponent up to 64) and `i ≠ 0`.

**`builtin`** gives a symbol a meaning that Kurt itself implements: a
calculator operation, as above, or a **role of the engine**. The engine
gives no symbol a meaning by its name alone -- only the roles that the
theories assign:

| role | in | what the engine does with it |
|---|---|---|
| `equivalence` | propositional.kurt: `builtin _iff_ equivalence` | a fact `A iff B` is used as `A implies B` and as `B implies A`; `def` may define with it |
| `disjunction` | propositional.kurt: `builtin _or_ disjunction` | `case` blocks for the alternatives of a fact `A or B or ...` close by "case-elim" (with propositional's "or-elim") |
| `negation`, `falsum` | propositional.kurt: `builtin not_ negation, false falsum` | an `assume A` block whose last line is `false` also gives `not A` ("not-intro") |
| `equality` | equality.kurt: `builtin _=_ equality` | `def` may define with it |
| `universal`, `existential` | logic.kurt: `builtin forall universal, exists existential` | the outer `∀`s of a fact are stripped (its variables stand for anything), `let` closes with the universal ("forall-intro"), `pick` opens from the existential ("exists-elim"); they need a binder with two arguments |
| `setbrackets`, `setbuilder`, `emptyset` | set.kurt: `builtin { } setbrackets, {_\|_} setbuilder`, `builtin emptyset emptyset` (`∅`) | sets by their elements and by a property: see below |
| `description` | logic.kurt: `builtin the description` | `the x P(x)` has the sort of its variable `x` (§4.4), in the type check and the kernel; it needs a binder with two arguments and `prop the 2` |

A role needs the matching `prop` signature (`prop _iff_ 0 1 2`), a role has
one symbol, and only a trusted theory -- one that comes with Kurt, or one
from a `-p` directory -- can assign a role, since it changes what the engine
derives (a calculator operation, like an axiom, also in other files, but not
with `--strict`). So a file's own `iff` or `or`, without propositional.kurt, is just a
relation.

**Sets** (set.kurt): with the roles of sets, braces make three
kinds of terms -- `{a, b, c}` by its elements (`({} a b c)`), `{x ∈ A | P}`
by a property (the set-builder, a term of the shape `{_|_}`), and `{}`, which is `∅`. So a rule about `{$y}`, like set.kurt's
"singleton" (`$x ∈ {$y} ≡ $x = $y`), never reads a set-builder or a list as
its one element (before, it proved `false`, `proofs/soundness/sets-by-their-elements.kurt`),
and `{(a, b)}` is the set with one element, the pair. For each set by its
elements in a line, Kurt adds the rules for it to the file (from the source
`<set enumeration>`, checked by the kernel like any rule): each element is one,
`c ∈ {a, b, c, d}` in one step ("element-3-of-4"), and membership is the
disjunction, `$x ∈ {a, b, c} ≡ $x = a ∨ $x = b ∨ $x = c` ("enumeration"),
which `case` splits -- for a set of constants of the file this rule is of the
set itself, otherwise of its length ("enumeration-n"). The order of the elements
counts for the terms, `{a, b} = {b, a}` follows from "extensionality". About
15 elements take a second or two; a disjunction of twenty or more is slow to
find.

With interval.kurt, `...` lists numbers: `{a, ..., c}` in steps of one
("range"), `{a, b, ..., c}` and `{a, b, ...}` in steps of `b - a`, for `a < b`
("progression", "progression-intro", "progression-infinite", ...) -- each
membership is an `∃ k ∈ Nat` (proofs/natural-numbers/progressions.kurt). One
or two elements fix the step; more, as in `{2, 3, 5, 7, 11, ...}`, would only
suggest a pattern, which Kurt can't know, so it refuses them: write a
set-builder, `{p ∈ Nat | prime p}`.

**The set-builder is one construct with three parts:** the variable `x`, the set `A` it ranges
over, and the statement `F` -- "the set of the `x` in `A` with `F`". Kurt writes it with two pieces
of syntax, one shape, `{_|_}` (a mixfix binder with two holes), and reads it as one
term with two arguments, the binding
condition `x ∈ A` (the variable and its set together, as in `∀ x ∈ A F`) and the body `F`. The
shape is read with the braces `{_}` and `{}`: after `{`, a `}` ends `{}`, anything else starts a
hole, which `}` ends (`{a, b}`) or `|` (the set-builder). The next fixed token of a shape ends a hole
at its own depth only: inside round brackets, or in the last hole, `|` is whatever else it is, the
divisibility of divisibility.kurt (`alias | divides`): `{n ∈ Nat | n | 12}` is the set of the
divisors of 12, and divisibility in the first hole needs brackets, `{(a | b), c}`. So the
variable is bound like by any binder (§4.4), the body is a statement (§5.1), and `x` ranges over
the elements of `A`. Without a set, `{x | F}` can be written, but set.kurt has no rule for it: unrestricted comprehension
would allow Russell's paradox (set.kurt's "separation" only carves a part out of a given set;
proofs/paradoxes/russell.kurt assumes it as an axiom of its own and derives `false`).

**Vectors and matrices** (matrix.kurt, `load matrix`): a bracket pair bound
to `matrixbrackets` (`builtin [ ] matrixbrackets`, both brackets of a pair declared with
`notation [_]`; a bracket pair takes no other role) makes literals of numbers -- `[1, 2, 3]` a row,
`[[1, 2, 3], [4, 5, 6]]` a 2x3 matrix row by row, `[[1], [3], [5]]` a column (a row
`[1, 2, 3]` and the one-row matrix `[[1, 2, 3]]` are the same value)
-- and the operations `add`, `subtract`, `negate`, `multiply` (a number times
a matrix, or a matrix times a matrix), `transpose`, `determinant` and the
comparisons `eq`, `ne` compute them exactly (`/` divides numbers only). Shapes
that don't fit give no value. Written over several lines, each line inside the brackets is a row,
as on paper:

    A = [1, 2, 3
         4, 5, 6]          ; is [[1, 2, 3], [4, 5, 6]]

In normal screen output, a matrix with two or more rows is printed on aligned lines, while row
vectors stay compact:

    [[  1, 20],
     [300,  4]]

This is display only. Saved `.kurt` source keeps the accepted input lines, and `format sexpr`
keeps its one-line structural representation. `format source` shows the spelling originally
entered for a stored formula.

(a line break inside a bracket pair bound to `matrixbrackets` -- `builtin [ ] matrixbrackets` --
without another one in it ends a row; elsewhere it is a space, also inside a
`[ ]` that isn't bound: the theory makes the brackets special, not Kurt). matrix.kurt has its own `+`, `-`, `·`, so it isn't loaded together
with number.kurt (§8.2); it computes with literals and has no laws for
matrices written with variables (for those: proofs/mafi1/matrices.kurt, over
a field). As everywhere with `calc on`, a name defined as a matrix
(`def A = ...`) isn't computed in the same line: replace it first, one step
per line.

A binding is like an axiom
(`1 + 1 = 2`, `2 + 1 = 3`, ...), so `--strict` rejects it outside the trusted
theories, and the symbols of a trusted theory can't be bound anew. Symbols
bound to calculator operations are constants: the binding supplies fixed semantics and reports
`const SYMBOL ; added constant` if that role was not already known. A variable or binding
operator cannot also be calculator-bound. Numbers are exact: integers, decimals (`0.1` is
exactly one tenth, so `0.1 + 0.2 =
0.3` holds), and fractions, which stay fractions (`1 / 3 + 1 / 3` is `2 / 3`).
What has no exact value isn't computed: `1 / 0`, `0 ^ -1`, `2 ^ 0.5`, and
`0 ^ 0` (which number.kurt leaves open). Neither is a result with more than
1000 digits, and a longer number literal is a `ScanError`.
`0 + x` and `1 * x` are `x`, `0 * x` is `0`. In number.kurt, `^` is
right-associative and binds more tightly than the prefix `-`: `- 2 ^ 2` is
`- 4`, and `2 ^ 3 ^ 2` is `2 ^ 9`. A decimal with an integer value is that
integer: `1.0` is `1`.

With `calc on`, a line may follow by computing -- it is not changed: it is
stored as written. It follows if its computed form follows (e.g. `1 + 1 = 2`
is computed to `2 = 2`, by calc), searched with the computed forms of the
facts written with `calc on` -- or, if not, as written (so `(1 + n) * (1 + n)
= 1 * (1 + n) + n * (1 + n)` is an instance of "distrib-add", and from
`7 = 1 + 6` follows `∃ k (7 = 1 + k)`). No symbolic simplification. A comparison of
numbers (e.g. `3 <= 4`, `2 + 2 < 5`) is proven directly "by calc", and a claim
follows "by calc" from a fact that computes to the same thing (e.g. `x = -25`
from `x = (-5) * 5`); a line that is a fact as written is cited as that fact, `by 11b`, not
`by calc(11b)`. (Before 0.9 each line was computed when it was read.) Results of
substitutions (`sub`, as in `induction` or `equal-elim`) are computed too:
substituting `k + 1` into `$x + 1` gives `k + 2`, not `k + 1 + 1`. While
matching a rule, a part of it is computed as soon as its variables have
values: with `$n := 3`, the `($n - 1)!` of "factorial-step" matches `2!`, and
after `def f($x) = $x * $x`, `f(3) = 9` follows in one step. And a condition
of a rule whose variables the claim fixed is computed if no fact gives it:
with `$m > 0 ⇒ A($m, 0) = A($m - 1, 1)`, `A(1, 0) = A(0, 1)` follows "by
A-succ-zero(calc)", without a line `1 > 0` (a condition with a variable the
claim leaves open is not computed). But `calc` doesn't
*solve*: the `$b / $c` of "gt-div-pos" doesn't match `0` while `$b` is still
unknown -- state such steps as their own lines, or use a rule that fits
(like "div-pos"). Nor does it combine a rewrite with a calculation: `x = 6`
doesn't follow in one step from `x = 2 * y` and `y = 3` -- write `x = 2 * 3`
in between, then `x = 6` follows by calc. **Not implemented on purpose:** solving for an
unknown while matching, or several steps at once, doesn't fit the idea that
each line is one step a reader can check (§6.1); the line in between is the
step.

**`calc on` is like a `use`.** A step by calc rests on more than the axioms of the
theories: number.kurt alone does not derive `123 * 456 = 56088`. So `calc on` acts as a `use` of
every true equation and comparison of numerals (and of the memberships the calculator decides,
`3 ∈ Nat`), and it is written like a declaration of the file, as `load` is: at the top level, once,
holding from its line to the end of the file, in the blocks too. It is not exported: a file that
loads one with `calc on` gets its theorems, not the calculator. There is no `calc off`: it would
take back axioms that earlier lines may have used. A file that should not compute -- an
exercise that asks for the steps -- does not say `calc on`.

*Why this is sound*, also for the files that load one with `calc on`. Every fact the calculator
gives is true in the numbers the theories describe (it computes exactly, with integers and
fractions), and so are the axioms of the theories (`kurt --lean` proves them in Mathlib). So
there is one model in which every axiom, every calc fact and every theorem holds, and no file
can derive a contradiction from them -- unless it adds false axioms of its own. In particular, a
file F that loads a theory T whose theorem `A` was proved by calc can not derive `not A`: F's
facts are T's axioms and theorems (and its own `use`s), so `not A` would follow in T as well, and
T, with `A` by calc, would be inconsistent already. What this rests on: the trusted theories bind
the symbols to the calculator (`builtin` is refused in a file that isn't trusted), and the
calculator agrees with their axioms -- it once did not: `0 ^ 0 = 1` (harmless, number.kurt leaves
it open) and the exponent laws for a negative base (together with calc, `1 = -1`; both fixed,
doc/kurt-soundness.md §8.16). The calc steps a result rests on are listed by `kurt --foundation`,
and `kurt --lean` proves them with `norm_num` and other tactics in turn (a step none of them proves
is a `sorry`, which Lean reports).

With `hint on`, the shell prints before each
prompt what could come next (`; hint: next, e.g. proof`): `proof` after a
`show`, in a proof its goal and then `qed`, in a chain its relation, in a
`case` block the other alternatives -- Tab on an empty line writes it.

**`breakpoint`**, a line in a proof file: at a terminal (or with `kurt -i
FILE`), checking stops there and the shell continues with that state -- the
open blocks, the facts, what is still to prove; try steps there, then write
the one that works into the file (Ctrl-D ends the shell). Without a terminal
(the playground, Kurt from Python), it shows that state and checking goes on.
In a file that another one loads, it is skipped. After an error, `kurt -i
FILE` likewise continues in the shell at the failing line, with the state
there (`keywords/45-breakpoint.kurt`).

**Tab in the shell** (at a terminal) completes: on an empty line the next step (as `hint`); after `=` with `calc
on` the value (`17*42=` and Tab gives `17*42=714`); a LaTeX shortcut its
symbol (`\forall` and Tab gives `∀`); after `load` a theory or a `.kurt` file
here; otherwise keywords, symbols and labels (`"and-` gives `"and-elim"`).
With several possibilities, Tab writes what they have in common, and a second
Tab lists them. It only writes text; every line is checked as usual.

`help` prints Kurt's own one-line description of every keyword, `help use` the one of `use`.

## 11. Known gaps (so you don't mistake them for bugs in your proof)

- Derivation is single-hop (§6.1) — chain several `A implies B` facts
  manually, one derived line at a time. The one partial exception: two
  facts using operators from the same declared `chain` (§4.6) combine
  automatically in one step (`$a < $b` + `$b < $c` → `$a < $c`, etc.,
  including `implies`/`iff` chains) — but that's still exactly one
  combination, not arbitrary-length automatic chaining.
- `and-elim` needs `load propositional` (or a manual axiom instance) — it is not
  hard-coded the way `and-intro` is (§8.1).
- A custom `brackets` pair does not disappear the way `(` `)` does — it
  stays a real operator, printed as e.g. `[]`/`{}` in s-expression form
  (§4.2).

### 11.1 Not implemented, maybe never

Features that were considered and left out, at least until after 1.0 -- some on purpose:

- **`calc` that solves** (§10): matching `$b / 3` against `0` while `$b` is
  still unknown, or a rewrite and a calculation in one step (`x = 6` from
  `x = 2 * y` and `y = 3`). On purpose: each line is one step a reader can
  check; write the step in between (`x = 2 * 3`, then `x = 6`).
- **`def` by pattern matching on constructors**: `constructors Nat 0, s`
  (`Nat` is built freely from `0` and `s`: every element is `0` or `s n`,
  `s n ≠ 0`, `s` injective), then `def fact 0 = 1` and
  `def fact (s $n) = (s $n) * fact $n` -- a recursive definition that is a
  definition, not an axiom. It would need the patterns to be constructors
  only, not to overlap, and the recursion to be structural (otherwise
  `def f (s $n) = f (s $n) + 1` gives `0 = 1`), and `constructors` is itself
  a claim about `Nat` (to be proven, or allowed only in trusted theories).
  Until then, recursive definitions are `use` axioms with a label (like
  "factorial-step" in number.kurt).
- **A normalizer for ring expressions** (like Lean's `ring`): a line "by
  ring" holding if both sides are equal as polynomials, e.g. the `ad - bc`
  computations of 2×2 determinants in one line. It would need a declaration
  of which operators form a commutative ring and a large piece of trusted
  code, and a reader couldn't check such a line by one rule -- the same
  reason as for `calc` that solves. Instead: each rearrangement is a line,
  with the laws of the theory (proofs/mafi1/ does so); missing laws, like
  `$a - ($b - $c) = $a - $b + $c`, belong into the theory.
- **`calc`/`eval` that unfolds a user's own recursive function**: print the
  value of e.g. `fact(3)` by repeatedly applying a function's own axioms
  ("factorial-base", "factorial-step" in number.kurt) until none apply, instead of
  only folding the small set of built-in arithmetic operations `calc on`
  already folds. On purpose: those built-ins are hand-coded,
  trusted, and provably terminating; a user's recursive axioms carry no
  termination or confluence check, so an automatic "reduce until done" loop
  over them is a different, riskier kind of automation -- it could loop
  forever on a badly-stated recursion, and printing a trusted answer instead
  of a checked proof would break the rule that every claim gets a reason the
  kernel can check (doc/kurt-soundness.md). Write the
  unfolding as an explicit one-step-at-a-time chain instead.

- **Sort parameters** (not there): a structure over a carrier of a sort of its own, e.g.
  the integers as a group, `group(Int, _+_, 0, -_)`. group.kurt's rules are over all objects
  (`$a ∈ $G`), and `+` takes numbers, so the instance doesn't fit the sorts. The operator could bring
  the sort along (polymorphic elements `$$a`, the sort of the use fixed by `+`), but group.kurt is full
  of `$a ∈ $G`, which a polymorphic variable may not be in (extensionality over the numbers alone
  would give `∅ = {∅}`), and its definitions would have to be families, one per sort: real sort
  parameters for `def`s and rules, with a soundness argument of their own. A
  file about the integers as a group states the group facts it needs for `+` itself.
- **Two substitutions in one formula** (not wanted): `sub $x $T (sub $y $N M)` is refused,
  and so is a `sub` in a goal. The search finds the value and the hole of a `sub` from the goal
  (`sub_solutions`), for one hole; two would make the matching higher-order unification. Only "the
  substitutions commute" needs it, for an older proof strategy -- preservation and Church-Rosser by
  parallel reduction need one `sub` per step (doc/kurt-current-limits.md §2.3).
- **A rule with a hypothetical premise for Kurt's own binder** (not wanted): the typing
  rule of a *named* `λ`, `has (extendx Γ x A) M B ⇒ has Γ (λ x M) (fun A B)`, is accepted but can't be
  used -- `x` is the binder of `λ x M` and an ordinary argument in the premise, and when the binder
  matches the goal's name, the other occurrence keeps the rule's own. Making it work would let the
  goal's bound name leave its binder, free in the premise -- the area of capture and eigen variables
  where the worst soundness bugs were -- and it would need a freshness condition Kurt can't state.
  The de Bruijn presentation of lambda.kurt has the general rule without the problem.
- **A second quantifier symbol for `let`** (not wanted): `let` closes a block with the one
  universal quantifier, `pick` opens one from the one existential. The sort of a binder distinguishes
  the ranges already (`∀ X` over sets, `∀ n` over numbers; second order as `let X ∈ ℘(Obj)`); a second
  symbol would be a second spelling, and its dispatch by sort would enter the kernel's block rules. A
  different display is notation (`tex`, `inline`).

### 11.2 Why no namespaces

Two theories loading symbols with the same name can't collide the way `import` does in most
languages: "a symbol is declared by one file only" (§8.2) -- `load number, field` simply can't
both declare `+`. Where you would expect to need a namespace -- a group's operation, `+` in one
group and `·` in another -- `group.kurt` uses an **operator variable** instead: its theorems are
stated over an operator variable `⋆` (`var star`, `notation _star_`, alias `⋆`), instantiated at a concrete operator as an
argument (`group(R, _+_, 0, -_)`, `tutorial/24`), not as a qualified name. (`field.kurt` and
`vectorspace.kurt` still declare their own `+`, so they are not loaded together with number.kurt.) "Which
`+`" is something you pass in, not something you look up.

Besides the theories that declare their own `+` (number.kurt, field.kurt, matrix.kurt, §8.2) and
`modal.kurt`, whose formula constructors `∧`, `∨`, `¬` collide with propositional.kurt's (§8.2), the
collision in the bundled theories is `⊢`: `modal.kurt`'s "A is a theorem" and
`lambda.kurt`'s typing judgment `Γ ⊢ M : A` are unrelated notations that happen to share
the glyph `⊢` (both the shape `_⊢_`). It only matters if one file loads both. (A token shared by
different shapes is no collision: lambda.kurt's `_:_` and set.kurt's `_:_→_`, §8.2.) A general lexically-scoped namespace ("open a
block, use a theory's notation inside it, close it, the notation is gone") sounds like the fix,
and the *infrastructure* for it already exists: `KnowledgeBase` is a stack of levels, and a
declaration (`infix`, `binder`, `arity`, ...) is visible only from the level that made it and its
descendants -- a lookup (`is_infix`, `is_binder`, ...) walks up `parent`, never sideways or down.

But there's a catch that makes this harder than it looks. When a block closes and one of its
formulas escapes to the surviving level (`assume`'s "impl-intro", `let`'s "forall-intro", ...),
any notation that formula needs travels with it -- the declaration is promoted to the surviving
level, the same way a `load`'s exported facts carry the notation they need (§8.2); otherwise the
surviving formula couldn't be printed or re-parsed. But that also means the declaration is no
longer scoped to the block once *anything* escapes using it: Kurt tracks every symbol "used in a
formula" (parent-chain aware, like the lookups above) and permanently refuses to redeclare it
differently anywhere reachable from that point on (`EvalError: symbol \`...\` has been already
used in a formula, declaring it now would change what that formula means`) -- on purpose, since
silently changing what an existing fact means would be unsound. So "open a namespace, use
conflicting notation, close it, reuse the symbol differently later" does not work
if anything inside the block survives it: the two meanings would need to be two different symbols
internally, not two lexical scopes of the same one.

A grammar declaration inside `assume`/`case`/`let`/`pick`/`proof` would not be scoped
to the block, for the reason above, so it is rejected there (§4.1, §6.2), as
`use`/`load`/`chain`/`inline` are (a `def` is allowed in a block: its
symbol is a constant of the block, gone when it closes, and no result may mention it -- so nothing
of it escapes, §6.2): `infix`, `prefix`, `postfix`, `brackets`,
`arity`, `binder`, `nested`, `flat`, `sym`, `alias`, `sort` and `default` must be declared at the top level, or inside a
`sandbox`/`expect` whose content is discarded anyway.
