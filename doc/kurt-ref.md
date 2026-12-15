# The Kurt Proof Language Reference

Kurt is a proof language in which a proof is readable, structured and automatically checked. The
paper [arXiv:2612.20362](https://arxiv.org/abs/2612.20362) introduces the language and its design.
The code is on [GitHub](https://github.com/harmeling/kurt-lang). The
[playground](https://www.kurt-lang.org) runs Kurt in the browser, without installing anything.

This reference was written by AI coding agents (Anthropic's Claude, in Claude Code) at the direction of
Stefan Harmeling, the author of Kurt. He reviews the changes but has not checked every line. The reference
describes the current behaviour of `src/kurt/kurt.py`.

---

This reference describes Kurt as it is: what each keyword does, what the grammar allows and what is
checked. Plans are not part of it. The logic itself is specified in `kurt-spec.md`, which is short
and normative. It says which symbols are variables, when a line follows, what a block proves, what
crosses a file boundary and who may state axioms. To learn Kurt, start with the tutorial
(`tutorial/00-check-a-proof-file.kurt`) or the keyword lessons (`keywords/00-true.kurt`). This
document is for looking things up once you know roughly what you are looking for.

Every claim below was checked against the interpreter while this document was written, with
`kurt FILE.kurt` or in the interactive shell. None was only read out of the source code.

## 0. The goal of Kurt

People who write programs can run their code and find out within seconds whether it does what
they meant. A proof on paper lacks this loop. A reader checks it, often days later. Proof
assistants give immediate feedback, but the proofs they check are often hard to read. Kurt is a
proof language in which a proof is readable, structured and checked at the same time. Each line
states one claim. Blocks for assumptions, cases, arbitrary objects and witnesses are indented, so
the structure of the argument is visible on the page. Kurt checks every line and says why it
holds, or which premise is missing. There are no tactics or rule names to learn. Kurt finds the
rules in the theories the proof loads.

Kurt is made for the reader of a proof, whether the proof comes from a person or a machine. As
machines get better at finding proofs, it matters more that people can read and understand them,
one step at a time. A checker that only answers *accepted* says that a claim holds, not why. Kurt's
output explains the proof line by line. The option `--foundation` (§1) says what a theorem rests
on: its axioms, definitions, admitted steps and computed steps. Whoever writes proofs, or learns to
write them, gets the feedback that tests give to programmers. The message for a failed line names
the rules that came closest and their missing premises. It tells the writer what to add next,
whether the writer is a person or an AI agent. Most of the larger proofs in `proofs/classics/` and
`proofs/mafi1/` were written by agents in this way.

Lean, Isabelle, Coq, Mizar, Metamath and other systems formalize large parts of mathematics. They
have large libraries and strong automation. Kurt does not compete with them in this. Its goal is
the readable proof.

For this goal, Kurt finds and reports *one* inference step per line (§6.1). A tactic or an
automated solver could go from the premises to a conclusion in one call. Such a tactic can save
work, but the file then does not contain the steps for a reader to check. One step need not be a
small step. A lemma, proved earlier or stated with `use`, makes a long argument a single step. So
the writer chooses how much detail a proof shows. The file
`proofs/classics/infinitely-many-primes-short.kurt`, for example, has Euclid's proof at the length
of the proof on paper. Kurt only rules out a step that the file does not show. This is the rule of
not writing "clearly" or "obviously" in a proof on paper, checked by the machine.

Kurt has no large library of formalized mathematics, and its automation is limited. Its kernel
(`doc/kurt-kernel.md` §7) does not depend on how the search reasons. The kernel has its own
unification, substitution, alpha-equivalence and handling of binders, which tests compare with the
search's versions. Both still call the same parser and the same rules of `flat`, `sym` and `calc`
for when two terms count as equal. A bug in one of these would fool the search and the kernel in
the same way, and the kernel's own checks could not catch it. The kernels of Metamath and HOL Light
keep this part inside their own small trusted core, so it is not shared with what found the proof.
Kurt instead keeps its logic, grammar and notation in readable `.kurt` files. The export to Lean
(`--lean`, §1) checks a whole proof again from outside.

### 0.1 Where Kurt goes beyond many-sorted first-order logic

The logic under Kurt is classical first-order logic with equality and sorts. The file
`doc/kurt-spec.md` specifies it, and `doc/kurt-kernel.md` §8 gives the soundness argument. Each
part below is added to that core or changes how it is used. For each part, this section says what
it is for, what it gives, what it costs and which alternative Kurt did not choose. The alternatives
are a plain many-sorted logic, another proof assistant, or leaving the addition out.

#### Schematic variables

Schematic variables (`%A`, `$x`, `$$x`, §3.2, §5.1) stand for all instances of a fact. The variable
`%A` ranges over statements, `$x` over the terms of a sort and `$$x` over terms of any sort. With
them, modus ponens, induction and the rules of `∀` and `∃` are one line of Kurt each, not
meta-theorems. The rules of logic are readable and are data, like the rest of a theory. No model
interprets `%A`. A fact with `%A` is read as the set of its instances, so the soundness argument is
about instances. A wrong rule that a user adds with `use` can make a theory inconsistent, because
the kernel checks steps, not axioms. The option `--foundation` lists what a fact rests on. The
alternative is rules as meta-level objects of a Hilbert or natural-deduction system, written
outside the language.

#### Sorts, their order and overloading

Sorts (§5.2) are declared as in `sort complex real` and `real _+_ 0 1 2`. A subsort is a subset. An
operator may have several signatures along nested sorts. A symbol gets the sort of its first sorted
use, and this sort is final. A file may set one `default` sort, once, at its top level. Sorts give
type errors without proofs, and they let `+` work for `real` and `complex` alike. A rule written
once with `$$x` holds at every sort. The user must know that a sort is final once used. Sorts form
only chains. There are no retracts and no subsorts defined by a property, so `Pos ⊂ real` is a set,
not a sort. The checker needs the sort of every symbol. It infers them, but sometimes a declaration
such as `set A` is needed before the first use. The alternatives are a single sort with the sorts
as unary predicates (`Real x`), or a type theory.

#### Names that nobody declared

A name in a claim that no `var`, `const`, `prop` or `sort` declaration covers becomes a constant at
its first use (§3.2, §3.4). In a statement place it becomes a statement. The keywords `let` and
`pick` introduce constants in blocks. So a proof reads like the proof on paper, without lines of
declarations. A typo, however, becomes a new constant. With `--strict` it is an error, and the
output lists what was added. The alternative is to declare every symbol with its sort before its
first use.

#### Binders with conditions, lists and a binding power

Binders (§4.4) take conditions and lists, as in `∀ x > 0 P`, `∃ x ∈ A, y ∈ B P` and
`sum k (1, n) f(k)`. The declaration `binder SYMBOL POWER` says how far the body reaches, and
`nested` says that a list of variables nests. This gives the usual mathematical notation, also for
`sum`, `lim`, `integral` and `{x ∈ A | P}`. A quantifier with a condition has rules of its own
(`∀ x > 0`), so a step does not first unfold the condition and then instantiate. Each binder's
rules are axioms of its theory, and the audit lists them. The syntax of the conditions is a
convention on which the parser and the kernel must agree. They do, because there is one
implementation of it. The alternative is plain binders only, with the condition written out in
the body, as in `∀ x (x > 0 ⇒ P)`.

#### Substitution in rules

A rule schema may contain the capture-avoiding substitution `sub x t P` (§6.2). With it, induction,
the quantifier rules and `∃`-introduction are single lines, stated once in the language. The
operator `sub` is allowed only in `use` and `def`, since in a claim it would only stand for its own
result. Capture avoidance is a part of the kernel that must be trusted (`doc/kurt-soundness.md` §3).
The alternative is substitution as an operation of the implementation, outside the language.

#### Equality modulo `flat` and `sym`

An operator may be declared associative (`flat`) and commutative (`sym`, §4.5). Two terms then
count as the same if their normal forms are the same. So `a + (b + c)` and `(c + b) + a` need no
proof, and no step is blocked by brackets or by the order of the arguments. The parser and the
kernel share these normal forms, so a bug there would fool both (§0). The declarations must be true
of the operator. A `sym` on `-` would make a theory inconsistent. The standard theories declare
only laws that they prove or that the audit lists. The alternative is to rewrite with the laws of
associativity and commutativity, one line each. A theory gets this in Kurt too, by not declaring
`flat` and `sym`.

#### Exact computation

With `calc on`, once at the top level of a file (§10), Kurt computes numerals exactly: integers,
fractions and powers. A fact that computes to the goal closes it, and `2 + 3 < 6` needs no proof.
The arithmetic of a proof stays out of sight, as on paper. The kernel computes every such step
again, so it contains a calculator, which is its own part of the trusted code. Only the operations
of the calculator count (`CALCULATOR_OPERATIONS`). So a computation never surprises, but the list is
a limit the user meets. The alternatives are a theory of numerals with an axiom for every sum and
product, or a decision procedure. The first is Kurt without `calc on`, which is the default.

#### Operator variables

An operator variable such as `var ⋆` with `notation _⋆_ 70 70` stands for an operator (§5.4). A
definition with an operator parameter, such as `group(G, _⋆_, e, ι_)`, unfolds into first-order
formulas about the operator it is given. This gives algebraic structures without namespaces and
without type classes. The definition of a group is one definition for all groups. An operator is
not an object, so the structure itself cannot be quantified over. There is no "for every group",
and one writes a rule per theory instead. Such a definition is a schema, not a formula. The
alternatives are quantifying over operations, as in second-order logic, or a theory with its
operations as parameters that is instantiated for each structure. Isabelle's locales and Lean's
structures and type classes work in this way.

#### Statements are not terms

Statement places are declared with `prop` (§5.1). A statement is not an object, and binders range
over terms. There is no choice operator (ε). The one description operator, `the x P(x)` of
logic.kurt, says something only where exactly one x has P(x) (§4.4). So the logic stays
first-order. Every step is a fact about objects, and the soundness argument stays short. There are
no functions with values in statements, no `if P then a else b` and no `ε`. Some proofs on paper
need a theory for this, such as the characteristic function defined by cases. The alternative is
the higher-order encodings of `proofs/logic-encodings/`.

#### Partial functions are total

The term `a / 0` is some object, and the rules carry the conditions, as in
`b ≠ 0 ⇒ (a / b) * b = a`. So there is no sort of the nonzero numbers and no hidden assumption,
as in Lean. The number `1 / 0` is some number about which nothing is known. A writer who forgets
the condition finds that the rule does not apply. The message for the failed line says which
condition is missing. The alternatives are a sort of nonzero numbers, or a guard in every term.

#### Definitions

A `def` is a conservative extension, and Kurt checks it (§6.2). It introduces a new symbol, it
does not recur through itself, and the free variables of its body are its parameters. A `def` in a
block is local to the block. So a definition cannot make a theory inconsistent. There are no
recursive definitions (§11.1). A recursive function is introduced in a theory by its equations as
`use` axioms, with a Lean proof or as an `axiom` in the audit. The alternative is a principle of
inductive definition in the logic.

#### Natural-deduction blocks and chains

The keywords `assume`, `case`, `let`, `pick` and `proof`/`qed` follow the rules of natural deduction
(§9). A chain such as `a = b` followed by `  < c` is a calculation (§4.6). So a proof is laid out
the way a person writes it. The indentation is the structure, and a block closed in the wrong place
is an error of the layout. The layout is part of the syntax, so a writer must learn it. A statement
that runs over several lines needs an open bracket or an operator at the end of the line (§2.1).
The alternative is a linear list of formulas with line numbers and justifications.

#### A certificate for each step

The search finds *one* step per line, and the kernel checks it again without search
(`doc/kurt-kernel.md`). A step that the kernel rejects stops the file. So each line gets immediate
feedback without trusting the search. The trusted part is small, the kernel and the parser, and the
explanation of a failed line can use the search freely. The kernel has a second implementation of
unification, substitution and alpha-equivalence, which must agree with the search. The
differential run and the fuzzer test this. A single step is all that the search offers, and there
are no tactics (§0). The alternative is tactics and a proof term, as in Lean or Coq.

#### Theories are files

Rules, grammar, sorts and notation are written in `.kurt` files that a proof loads (§8). Only
labelled facts and the symbols they need cross a file boundary (`load`, `local`). So the logic is
data that a reader can open, read and change, and no theory is built into the program. There are
no namespaces (§11.2), so one file alone declares the syntax of a symbol. Another file may add
signatures, as complex.kurt does for `+`. Each file that uses a theory pays its load time.
`load number` takes a few seconds. The alternative is a library built into the program, with fixed
names.

#### Visible gaps and errors as tests

An unfinished step is admitted visibly with `todo` (§6.3), and every report lists it. An
`expect "ProofError"` checks that an error happens (§9.6). Each fact reports what it rests on
(`--foundation`). So an unfinished proof cannot pass for a finished one. A rule of the checker has
a regression test written in Kurt. A `todo` is a gap on which the whole file depends until it is
filled. Nothing prevents a writer from leaving one, but every report and `--foundation` list it,
and `--strict` counts it. The alternative is a `sorry` that only a warning shows.

#### Time budgets

The search for a line has a time budget (§1), 60 seconds on the command line and 30 seconds in the
editors. A line that runs out of it fails with a `ResourceError`. It is neither proved nor refuted.
So a check always ends, and a garbled statement cannot make an editor hang. A proof that needs more
time fails on a slow machine until the budget is raised with `--budget`. A `ResourceError` is no
verdict. The alternative is no limit.

#### Export to Lean

The option `--lean` exports a checked proof to Lean 4, step by step from its certificates. The
rules of a theory with a `lean` line become theorems, the others axioms. This gives a second,
independent check and the audit of the theories. Not every file can be exported yet. Finite sets,
some linear algebra and the files with `sorry` are exceptions. Lean 4 with Mathlib checks the
export, a set of tools the user may not have installed. The alternative is the checker alone.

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

The playground at [www.kurt-lang.org](https://www.kurt-lang.org) runs the same Kurt in the browser
and checks the proof as you type. Its menus have the tutorial, the keyword lessons, the exercises,
the theories, the proofs of a lecture (mafi1) and the proofs of the paper (classics, natural
numbers, analysis). A link can open one of these files. It is `https://www.kurt-lang.org/#file=`
followed by the file's path in the playground, for example
`#file=exercises/01-knights-and-knaves/2-two-islanders.kurt`,
`#file=tutorial/02-prove-an-implication.kurt` or `#file=theories/set.kurt`. With `&line=12` after
it, the link opens the file at that line. The link shows the file's current version, and an
exercise loads its scene. The command "Copy link to this proof" in the menu File gives such a link
for a file opened from a menu, as long as the file is unchanged. For an edited file, the link
contains the text itself.

Without a file name, Kurt starts the shell. With a file name and without `-i`, Kurt checks the
whole file and prints `Proof checked`. If `todo`s are left, it prints
`Proof almost checked: N todos.` and a list of where they are. The exit code is `1` if checking
the file raised an error, and `0` otherwise. So a script, such as a CI job or a grader, can tell a
failed check from a successful one without reading the error text. Leftover `todo`s still exit
with `0`, because a `todo` is a placeholder that the writer set on purpose, not a failure. Errors
raised only while typing in the interactive shell don't change the exit code either.

#### All errors (`-a`, `--all-errors`)

By default, a check stops at the first error. With `-a`, it goes on after an error in the checked
file, so it finds all errors that don't depend on each other. Each error is printed when it is
found, and the lines after it get their reasons as usual. The file ends with
`Proof not checked: N errors.` and the exit code `1`. To go on, Kurt does internally what a writer
would do to get past the error. The file isn't changed. Kurt handles four cases:

- A formula that can't be derived is admitted, as with `todo`. So the lines that use it don't fail
  because of it.
- A block that doesn't close is closed anyway, and its claim counts as admitted. This is a proof
  whose goal isn't reached, also at the end of the file. Any other block is discarded, as `break`
  does. The line that closed the block is then checked on its own.
- A claim without a proof counts as admitted.
- Any other line is dropped, as in the shell. This is a line that can't be read, a wrong use of a
  keyword or a type error. If the line opens a block, the block is skipped too. The same holds for
  the `proof` of a `show` that can't be read. A dropped line may cause later errors, for example
  when a `def` failed.

The admitted lines are errors, not `todo`s. They aren't listed as `todo`s, the file gets no
`.kurtc`, and the result is a failure. Some errors still stop the check. These are an error in a
file that the proof loads (and on a `load` line), any error inside an `expect` block, where the
error is the expected result (§9.6), and a `KernelError`. The editors (`kurt --lsp`) and the
playground show all errors by default. From Python, `kurt.RunConfig(all_errors=True)` turns this
on. Then `CheckResult.errors` lists the errors, and `error` is the first one.

#### Where a proof is slow (`--profile`)

The command `kurt --profile proof.kurt` checks the file as usual. Then it prints the ten slowest
lines on the standard error, each with its time, its search steps and the part of the time that the
kernel took. The `load` line has the time of the files it loads, and cached files cost nothing. The
search of a failed line, which explains the failure, counts on that line.

    the slowest lines of proof.kurt (1.37 s in all; seconds, search steps, and the seconds of the kernel in them):
        0.85 s        0 steps   0.00 s kernel      1  load logic, number
        0.40 s     1200 steps   0.02 s kernel     14  x + y = y + x

From Python, `kurt.RunConfig(profile=True)` fills `CheckResult.profile`, which is also part of
`--json`. It has a record for each line with the fields `file`, `line`, `seconds`, `steps` and
`kernel` (in seconds). The editors (`kurt --lsp`) mark a line that took 2 s or more with a
diagnostic of the kind Information (`slow line: 2.4 s, 5300 search steps`). They also write the time
into the hint at the end of the line. An editor that asks for it gets two more notifications. It
asks with the initialization option `heat`, which is VS Code's `kurt.heat.enabled`, on by default.
The notification `kurt/progress` names the line being checked, at most ten times a second, so that
the editor can tint the lines done and the line at work. The notification `kurt/profile` gives the
time, steps and kernel seconds of each line after the check, for a heat map of the lines. The
message `kurt/cancel` (with `uri`) from the editor stops the running check at its next step. The
editor learns this from `kurt/progress` with `done` and `cancelled`. VS Code's status item shows
`Kurt: checking 12/84` and a menu with the command to cancel.

#### Time budgets (`--budget SECONDS`) and cancelling a check

The search for one line normally takes a fraction of a second. A false claim among many facts can
take minutes, because the search tries every combination before it gives up. A budget stops it.
The command `kurt --budget 10 proof.kurt` allows each line 10 s of search. A line that takes longer
fails with a `ResourceError`:

    ResourceError: the search for this line stopped after 10 s, its budget -- the line is
    neither proved nor refuted; a larger budget may decide it (...)

This is a kind of error of its own, apart from a `ProofError`, which is a rejection. It says
nothing about the line, only that the search didn't finish. A budget never changes which steps are
accepted. It only stops the search early, and the kernel isn't involved. With `--all-errors`, the
check goes on after it as after a `ProofError`, and the line is admitted (see above). The keyword
`expect` can't name `ResourceError`, as it can't name `KernelError`. So a proof file can't depend on
a budget. An `expect "ProofError"` whose line runs out of budget is an error, not a confirmation.

The command line allows 60 s per line unless `--budget` says otherwise. `--budget 0` means no
limit. The editors (`kurt --lsp`) allow 30 s per line, set by the initialization option `budget`
(0 for none). The playground and `scripts/grade_exercise.py` allow 30 s too. The grader has the
option `--budget SECONDS`. The budget applies to every line checked, also in the files a proof
loads.

From Python, `kurt.RunConfig(time_limit=10)` sets the budget in seconds. The default is the 60 s of
the command line, and `time_limit=None` means no budget. `kurt.RunConfig(step_limit=5000)` sets a
budget of search steps instead, or as well. A search step matches a goal against one fact, or a
premise against the facts. The search makes about 1000 to 4000 steps a second, and the count is the
same on every machine. `CheckResult.exhausted` says that a line used up its budget. Its entry in
`errors` has the kind `ResourceError`, and the JSON of `--json` says the same. A line without a
verdict is a result of its own. In the events of `--json` it is an `undecided` event, not an
`error`. The editors show it as a warning, not as an error. The grader's outcome is `NOT DECIDED`
(exit code 2) when nothing else is wrong.

The option `kurt.RunConfig(cancel=f)` calls `f()` at every step and every line. When `f()` returns
true, the check stops with a `ResourceError` at the current line, and `CheckResult.cancelled` is
set. The lines after it are not checked, also with `all_errors`. For example,
`cancel=event.is_set` stops the check when another thread sets a `threading.Event`. The language
server uses this to stop the check of a text that was edited in the meantime, and on the client's
`$/cancelRequest`. A program that embeds the server sets `LanguageServer.cancel = f` to stop its
check in the same way. The playground does this with a function `f` that reads a flag in a
`SharedArrayBuffer`. Its Cancel button sets the flag, so the worker that runs the check need not be
killed.

#### Progress

From Python, `kurt.RunConfig(progress=f)` calls `f` with a dict when a file starts, at each of its
statements and when it is done. The dict has the fields `file`, `line` (of `lines`), `index` (of
`files`) and `done`. The files are those checked so far. A theory that the session checked before
and that didn't change is not checked again. The playground shows this as a progress bar.

#### Strict mode (`-s`, `--strict`)

In strict mode, the checked file may not contain `use` or `todo`, nor the claims `flat`, `sym` and
`builtin`, nor `save`. The same holds for every file it loads that isn't trusted. A `chain` there
needs its rules proved before it (§4.6), and every symbol must be declared before its use (§3.2).
So everything has to be proven from the theories that come with Kurt, or from the ones found in a
directory given with `-p DIR`, such as the axioms of an exercise. These are the *trusted* theory
files. A `use` inside a `sandbox` or `expect` stays allowed, since their content is discarded.
Strict mode is an option of the command line, not a statement in the file, so that a file being
graded can't switch it off.

#### Certificates of a file (`.kurtc`)

After a file checks completely, with no error and no `todo`, Kurt writes `foo.kurtc` next to
`foo.kurt`, if the directory is writable. It holds the certificates of the file's claims (§6.5) in
JSON, with the hash of the file and of the files it loads. When `foo.kurt` is checked or loaded
again unchanged, each claim first tries its stored certificate. Kurt rebuilds the certificate with
the facts as they are now and lets the kernel check it. A step of the line itself that the line
cites, such as `17a`, is first tried from its own stored certificate. A step found while `calc on`
computed the line is tried in that pass only. Only if the stored certificate doesn't work does Kurt
search as usual. So the output is the same, only faster. For the proof files of this repository it
is up to five times faster. A `.kurtc` can't make Kurt accept anything that the kernel doesn't
check. A wrong or outdated one only costs the time of the search, so it is also used with
`--strict`.

Kurt writes and uses `.kurtc` files when it runs as `kurt`, on the command line or in the shell.
From Python it does so only in a session with `kurt.RunConfig(kurtc=True)`. For a text
(`check_text`), it does so only for the files the text loads, not for the text itself. The command
`kurt --strict foo.kurtc` checks `foo.kurt` with the same options as `kurt --strict foo.kurt`.

The theories that come with Kurt come with their certificates. The package has them next to the
theories, and the single-file `kurt.py` embeds them. The script `scripts/build_certificates.py`
makes them. In them, a theory of Kurt is named `<kurt>/propositional.kurt`, not by where it is, so
they fit wherever Kurt is installed. If a theory's directory isn't writable, its new certificates go
to the cache directory, `$XDG_CACHE_HOME/kurt` or `~/.cache/kurt`. A `.kurtc` that is up to date
isn't written again. With the certificates, `load divisibility` in the single-file `kurt.py` takes
1.2 s instead of 8 s.

#### The result as JSON (`--json`)

The command `kurt --json foo.kurt` checks the file and prints the result as JSON, with the exit
code as above. The result has these fields:

- `ok`, `complete` (also no `todo` left), `error`, `error_kind`, `error_line` and `failure` (why a
  step failed, §6.1),
- `errors`, each with its `kind`, `line`, `column`, `message`, `failure`, and the `file` for an
  error in a loaded file (with `--all-errors` all errors, else the first),
- `exhausted` and `cancelled` (a budget was used up, the check was cancelled, see above),
- `todos`, `loaded` (the files it loaded, also through other files), `foundations` and `profile`
  (see `--foundation` and `--profile`),
- the text `output`, and `events`, a record for each printed line.

An event has the source `line`, its `id` (`5`, `5a`, `11-13`), its `kind`, its `level`, its `text`,
its `reason` as printed, the `rule`, the lines it `uses`, its `label` and the user's `comment`. The
kind is one of `step`, `claim`, `open`, `close`, `assumed`, `load`, `declaration`, `expect`,
`error`, `undecided`, `text` and `other`. An `undecided` event is a `ResourceError`, with no
verdict. Where they apply, an event also has its `steps` and `schema`, its `cites` (everything that
a step by an instance of a rule cites) and its `chain` (for a line that continues a chain, the line
of its left side). An `error` or `undecided` event has its `error_kind` and `failure`:

    {"line": 5, "id": "5", "kind": "step", "level": 0, "text": "B", "reason": "5 by rule(4)",
     "comment": "modus ponens", "rule": "rule", "uses": ["4"]}

From Python, the same comes from `kurt.check_file(path)` or `kurt.check_text(text)`, as a
`CheckResult` with `.events` and `.to_json()`. A text is never trusted, whatever name it is given.
Under `strict` it may not `use`, because trust comes from where a file is read. The editors and the
playground need one exception. A text that is the unchanged text of a theory of the running Kurt,
under its path or any other name, is that theory and is trusted like it. It declares what `load` of
the theory declares. A changed text is not trusted. Like the command line, the module refuses to
check under `python -O`, which removes Kurt's internal checks.

#### Sessions and the shell from Python

The options of a check are a `kurt.RunConfig`, given to a `kurt.Session`. For example,
`s = kurt.Session(kurt.RunConfig(strict=True))` makes a session, and `s.check_file(path)` or
`kurt.check_text(text, session=s)` checks in it. The options are these:

- `strict`, and `paths`, the trusted theory directories, as `-p`,
- `search_cwd`, which lets `load` also look in the working directory (`False` for the grader),
- `untrusted_paths`, directories searched first, without trust,
- `overlays`, pairs of an absolute file name and a text that `load` reads instead of the file,
  such as an editor's unsaved text,
- `kurtc`, `comment_indent`, `line_numbers`, `all_lines` and `all_errors`,
- `time_limit`, `step_limit`, `cancel`, `progress` and `profile` (see above).

A session keeps what it has checked between its checks. A process runs one check at a time.
`Session.check_file` and `check_text` also take `certificates=True` and `foundation=True` (below).
The first fills `CheckResult.certificates` with the certificate of each line as `cert` shows it,
which is not part of `to_json`. The class `kurt.Shell(config)` is the shell as an object, for the
playground and the editors. Its method `start_text(text)` or `start_file(path)` checks a proof and
stops where `kurt -i` would: at the first `breakpoint`, at the failing line or at the end. The field
`stopped` says which. The method `feed(text)` checks more lines there and returns what Kurt prints,
and `accepted` lists the lines it accepted. The methods `next_steps()`, `completions(line, word)`
and `summary()` say what the shell would say.

#### Does the file prove a given theorem?

The fields `ok` and `complete` say that the file checks, not what it proves. An empty file is
complete. The method `result.proves(statement, label=None)` says whether the file proves
`statement` at its top level. The statement must be derived in this file by steps that rest on no
admission. So it must not be a `use` or a `def`. It must not be a `todo`, or a claim whose proof
contains one anywhere, needed or not. Its proof must not use a fact that was admitted, such as a
`todo F` before it or a claim admitted after an error with `--all-errors`. It must not be a fact of
a loaded file, a claim that is withdrawn with `break`, or a claim proved only inside a block. With
`label`, or with a label written in the statement as in `proves('A ⇒ B "ab"')`, the fact must carry
that label. Without one, any label will do.

The statement is written as Kurt reads it, with or without `show`, and it is read in the file's
final context. So `A ⇒ B` and `A implies B` are the same statement, and so are `A ∧ B` and `B ∧ A`,
because `∧` is `sym`. A statement that the file can't read, because it uses a notation that the
file doesn't declare, is one that the file doesn't prove. The method
`result.proof_of(statement, label=None)` says how the file states it. The answer is `'proved'`,
`'admitted'` (a `todo`, or a proof that rests on one or on an error), `'assumed'` (`use` or `def`),
`'loaded'` (a fact of a loaded file, not proved here) or `None` (not stated at the top level). When
the file states it more than once, the best answer counts.

The field `result.loaded` lists the files that the check loaded, directly or through other files,
by their paths. A grader checks it against the files that a solution may load. The script
`scripts/grade_exercise.py` allows only what the exercise loads. A file that states the answer is no
proof, even if the solution derives the answer from it in one step. Neither method says anything
after a check that stopped at an error. Then `proves` is false and `loaded` is empty. With
`all_errors` the check runs to the end, and `proves` separates the claims with sound proofs from
the ones admitted after an error.

    >>> result = kurt.check_text('load propositional\nprop A, B\nshow A ∧ B ⇒ A "a"\nproof\n    assume A ∧ B\n        A\nqed\n')
    >>> result.proves('(A and B) implies A'), result.proves('A ∧ B ⇒ A', 'b'), result.proof_of('A')
    (True, False, None)

#### A proof as a link (`--share`, `--unshare`)

For an edited proof, the playground's command "Copy link to this proof" (menu File) makes a link
that holds the whole proof. The link is `https://www.kurt-lang.org/#proof=CODE`. Here CODE is the
text of the file as UTF-8 bytes in base64, with `-` and `_` instead of `+` and `/` and without the
`=` padding. There is no compression and nothing secret, so anyone can read it. An optional
`&folder=tutorial/` after it says where the proof's `load`s find their files. The command
`kurt --share foo.kurt` prints this link for a file without checking it. The command
`kurt --unshare LINK` prints the proof of a link, or of the bare CODE. So
`kurt --unshare LINK > foo.kurt` gives a file to check. A very long proof makes a link of a few
thousand characters, which browsers and chat programs may cut. For a file that the playground has,
a link such as `#file=exercises/01-knights-and-knaves/2-two-islanders.kurt` is short. The same
works without Kurt, in Python:

    import base64
    def share(text):                  # the link of a proof
        return 'https://www.kurt-lang.org/#proof=' + base64.urlsafe_b64encode(text.encode('utf-8')).decode().rstrip('=')
    def unshare(link):                # the proof of a link
        code = link.split('#proof=')[-1].split('&')[0]
        return base64.urlsafe_b64decode(code + '=' * (-len(code) % 4)).decode('utf-8')

In a shell, the link of a file is
`python3 -c "import sys,base64; print('https://www.kurt-lang.org/#proof=' + base64.urlsafe_b64encode(open(sys.argv[1],'rb').read()).decode().rstrip('='))" foo.kurt`.
In the library, the functions are `kurt.kurt.share_link(text)` and `unshare_text(link)`. The second
also gives the folder.

#### What a fact rests on (`--foundation`)

The command `kurt --foundation foo.kurt` checks the file. Then it shows for each fact at the top
level its class. The class is `axiom` (`use`), `definition` (`def`), `todo` or `theorem`. A theorem
is a proved line, or a `show` with its proof. For a theorem, the command also shows what it rests
on. These are the `use` axioms and `def`s that the steps of its proof cite, directly or through the
facts they cite, sorted by file. They are also the `todo`s that admit a step, and the steps computed
by the calculator (`calc on`). A computed step is shown with the bindings of its symbols and the
file whose `builtin` made them, as in `` `+` add, `=` eq of number.kurt``. A fact without a label is
named by its line (`line 12`), with its statement in its own heading. An unlabelled `use` is an
axiom of the file like a labelled one, except that it isn't exported.

Kurt finds this by walking the certificates of the steps (§6.5). It walks through the blocks. A
block's result rests on what its last line rests on. The block's own assumption is discharged when
the block closes, so it is no postulate. Kurt also walks into the theories the file loads, where a
loaded theorem brings what it rests on in its own file. A theorem with no `todo` behind it is
*established, relative to* these axioms and definitions. A theorem with a `todo` behind it is
*accepted relative to* them. With `--all-errors`, a line admitted after an error counts like a
`todo`. The class of a fact stays what it is (§6.3.1). A `use` is an axiom, also where it could be
proved.

After the facts, the command shows the reverse direction: each postulate with the facts that rest on
it. When an axiom changes, this list says which facts are affected. For whoever chooses a trusted
set of theories, such as a reviewer or a teacher, it says which `use`s a theorem really needs. The
command `kurt --foundation LABEL foo.kurt`, or `kurt foo.kurt --foundation LABEL`, shows one fact,
found by its label or its line. For a theorem it shows what the theorem rests on. For an axiom,
definition or `todo` it shows the facts of the file that rest on it. In an editor (`kurt --lsp`),
the hover of a theorem at the top level says this in one line:
"rests on: 2 axioms of gauss.kurt, 3 axioms of natural.kurt, 1 def, the calculator, no todo". Each
file name is a link to the first of its axioms used.

    gauss.kurt: what each fact at its top level rests on

    "gauss" (line 12, theorem): established, relative to 4 axioms, 1 definition and the calculator
        gauss.kurt: "sum-def" (line 5), line 14 computed by the calculator (`+` add, `=` eq of number.kurt)
        natural.kurt: "induction" (line 40), "plus-zero" (line 22), ...
        equality.kurt: "equal-elim" (line 23)

    each postulate, and the facts above that rest on it:
        ...

The rules that a `chain` declaration stands for appear as `` the rules of `chain = < <=` ``. From
Python, `kurt.Session().check_file(path, foundation=True)` and its `check_text` fill
`CheckResult.foundations` with one record per fact. A record has the fields `label`, `line`,
`file`, `text`, `class`, `status` and `rests_on`. The status is `established` or `accepted`, or the
class of an axiom, definition or `todo`. Each postulate in `rests_on` has its `kind` (`use`, `def`,
`todo`, `calc` or `admitted`), `file`, `line`, `label` and `text`. For `calc` it also has
`bound_in`, the files of its bindings. The method `result.foundation("gauss")` finds a record by its
label or line, and `kurt --json` includes the records as `foundations`. Nothing is stored for this.
It is computed from the certificates after the check, so it costs nothing when it isn't asked for.

#### The language server (`--lsp`)

The command `kurt --lsp` is a language server for editors. It speaks the Language Server Protocol
over standard input and output, with VS Code (the extension of kurt-syntax), Emacs (Eglot) and
Neovim. A file is checked when it is opened and when it is saved. A client can also ask for checks
while typing, after a short pause. Errors and `todo`s appear as diagnostics at their lines. The
reason of each checked line appears at its end, as an inlay hint, and on hover. What a line prints
besides a reason appears on hover too, up to its first 60 lines. Examples are `builtin`, `infix`,
`theory` without arguments and `cert 14`. A line without a certificate says on hover what it does,
with its own symbols. For `var a, b` it says that "`a`, `b` stand for anything ...", and for
`notation _^_ 75 74` it says that `^` is right-associative. The same holds for `calc on`, `tex` and
other declarations. A theorem at the top level says what it rests on, as in
"rests on: 3 axioms of propositional.kurt, 1 def, no todo" (see `--foundation`).

A line inside a proof that nothing cites is shown in grey. It is a hint with the tag
"unnecessary", like an unused import in a program. The command `kurt --unused` names these lines.
Kurt finds them by going backwards from what must stay, along what each step cites. What must stay
are the lines at the top level, the labelled lines, `qed`, and the last line of a proof when it is
the goal. A block's result cites the block's last line and its first line. So a block whose result
nothing needs is grey as a whole. Some lines are not shown in grey although nothing cites them. A
line that states a block's result again, such as `∀ x Q(x)` after a `let` block, an assumption, or
the line before it helps the reader, and the hover says that Kurt doesn't need it. Only lines of
`proof`, `assume`, `let`, `pick` and `case` blocks are reported, and only in a file without errors.
That nothing cites a line doesn't mean that it could be deleted, since a step may be found without
citing a line that helped. Completion knows the state at the cursor. It offers the next step, the
value after `=` with `calc on`, LaTeX shortcuts, theories and names. Positions follow the UTF-16
convention of the protocol, so mathematical symbols before a completion or a hint don't shift it.

The initialization options are these:

- `theoryPaths`, more trusted theory directories,
- `strict`,
- `allErrors`, all errors of a file, the default (`false` gives only the first, as `kurt` without
  `-a`),
- `budget`, the seconds of search per line, 30 by default and 0 for none (a line that takes longer
  gets a `ResourceError` diagnostic, a warning with no verdict, see "Time budgets" above),
- `checkOnChange`, also accepted as `checkOnType`, off by default,
- `checkOnChangeDelay` in seconds, 0.3 by default,
- `heat`, the notifications `kurt/progress` and `kurt/profile` (above).

A check of a text that is edited while the check runs stops at its next step. The request
`kurt/check` (with `textDocument`) checks a document at once and answers `{"ok": ...}`. The
directory of the edited file is searched first, but it is not trusted. Only an explicit theory path
gives trust. When an open document loads another open document, Kurt checks the current unsaved
text of the loaded document. Closing a document clears its diagnostics.

#### The files a proof loads (`--deps`)

The command `kurt --deps foo.kurt` shows the tree of the files that `foo.kurt` loads. It reads them
from their `load` lines, before anything is checked. Each file comes with the state of its
certificates and the dates of the file and its `.kurtc`:

    gauss.kurt  -- certified  (file 2026-09-29 06:11, certificates 2026-09-29 06:13)
    └─ analysis.kurt  -- certified  (file 2026-09-28 16:11, certificates 2026-09-29 06:13)
       └─ natural.kurt  -- out of date: the file changed since  (file 2026-09-29 07:02)
          ├─ set.kurt  -- certified, but logic.kurt changed since  (...)
          ...

The state "certified, but ... changed since" means that the certificates fit the file, but a file
it loads has changed. They are still tried the next time, and the kernel checks them. They are
written again after that. After the tree, `--deps` checks `foo.kurt` without printing it. Then it
lists the symbols that the file uses from theories it doesn't load itself, sorted by theory. An
example is `` logic.kurt: `forall` `` for a file that loads only `natural` and writes `∀` (see
`load`, §8.2).

#### The `.kurt` file is the only source of truth

Everything else is derived from the `.kurt` file, can be deleted and is never trusted. A `.kurtc`
only holds hints, which the kernel checks each time. The reasons Kurt prints and the output of
`cert` only show a check that already happened. The command `save` writes Kurt source again, not a
snapshot of facts. The command `kurt foo.kurtc` shows the certificates of `foo.kurt` line by line,
as `cert` does. It shows the goal, the rule with its file and line, the values of its variables,
the facts it uses and the blocks it closes. Kurt checks `foo.kurt` for this without printing it,
using the `.kurtc`, so what is shown was checked by the kernel. The first line says whether the
`.kurtc` still belongs to the file.

#### Documents (`--latex`, `--markdown`)

The command `kurt --latex proof.kurt` writes a checked proof as the document `proof.tex`, and
`kurt --markdown proof.kurt` writes `proof.md`. Each line appears in mathematical notation,
indented by its block, with its reason. The certificates follow at the end. A line that continues a
chain is written as in mathematics, with its relation and its right side (`= x`), without the left
side that Kurt repeats. How a symbol is written comes from its theory:

    tex alpha \alpha                    ; a symbol
    tex sum \sum_{$1=$2}^{$3} $4        ; $1, $2, ... the places of the arguments, in the order of
                                        ; the shape (`notation sum_(_,_)_`: the variable, a, b, T)

A `tex` line is only output. Nothing that Kurt checks changes, and `load` exports it. The `tex`
lines and the `lean` lines (below) belong in the theory files, next to the symbols they write, not
in a file of their own. Kurt's theories in `src/kurt/theories/` keep theirs there. Without a
declaration, Greek letters and symbols are written by their LaTeX names, and longer names upright
(`\mathrm{abs}`). A variable `$x` is written as `x`, and as `\mathsf{x}` only where a constant `x`
is in the same formula.

#### Lean (`--lean`)

The command `kurt --lean proof.kurt` writes the Lean 4 file `proof.lean` of a checked proof. The
export is a prototype. Kurt doesn't run Lean itself, and the last line it prints is the command
for that. The command `lean proof.lean` then checks the proof again with Lean's kernel. Kurt writes
each step from its certificate, as the rule with the values of the certificate, with its premise
from the cited facts. It writes the theories' rules as Lean `axiom`s, except those with a proof in
Lean (see below). So Lean checks the proof, not the theories.

Kurt's objects are one type `Obj`, and its statements are `Prop`. A `flat` or `sym` operator comes
with its associativity or commutativity as an axiom, since this is what the declaration asserts.
The statement `∀ x ∈ A P` becomes `∀ x, x ∈ A → P`, and `∃ x ∈ A P` becomes `∃ x, x ∈ A ∧ P`, as
"forall-cond-def" and "exists-cond-def" of §4.4 say. Any other binder is a constant applied to
`fun x => ...`, so `sum i (a, b) T` becomes `sum a b (fun i => T)`. The statement `∃! x P(x)` of
logic.kurt becomes what its definition says, `∃ x, P x ∧ ∀ y, P y → y = x`, through its `lean`
line.

A `def` becomes a Lean `def`, with its defining equation proved by `rfl`. A `def` inside a block
becomes an `obtain ⟨t, h⟩ : ∃ t, t = R := ⟨R, rfl⟩` in the proof, so it is local as in Kurt. A `def`
over a tuple, such as `def coprime($a, $b) ⇔ ...`, becomes a function of the components,
`coprime a b`. The `def`s of the symbols in what a step cites from a loaded file become Lean `def`s
too. A `case` step becomes `rcases`. A symbol that is applied and is also an object, as in `f a` and
`f : A → B`, is an `Obj` applied with `k_apply`. Without a theory of numbers, a number is a
constant of its own (`k_num_17 : Obj`), unless a theory maps the numeral, as field.kurt does
(below). A `calc` step is then not translated. It becomes a `sorry`, listed at the end of the file.
The rules of propositional.kurt, logic.kurt and equality.kurt are theorems of Lean's logic. Each
has a line `lean "label" grind` (see below), and `invimplies` has its own `lean` line. So Lean
checks the logical rules that a proof uses, with or without Mathlib.

#### Lean with Mathlib

A theory says how its symbols read in Lean, as `tex` does for LaTeX. Except for
`lean invimplies ($2 → $1)` of propositional.kurt and the `∃!` of logic.kurt, these lines need
Mathlib. The template runs to the end of the line, and `$1`, `$2`, ... are the places of the
arguments. There is one template per number of arguments, so `-` has two. A `lean` line is only
output, and `load` exports it:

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

A `lean` declaration replaces the one of a file it loads, for the same number of arguments. An
overloaded operator (§5.2) is written by the least sort of each occurrence. The line
`lean SORT OP TEMPLATE` gives the template for the profile of that sort. Otherwise the operator's
own `lean` line counts. For `+` of `ℝ` and of `ℂ`, both give Lean's `+`. The arguments are cast to
the type of the profile. The places of a binder are its condition, if it has one, and its body,
both as functions (`fun x => ...`), and the arguments between them. A range `(a, b)` counts as two
places, so in `sum i (a, b) T` the place `$1` is a, `$2` is b and `$3` is the body.

The word `member` declares a set of numbers. It gives a definition, the set of the embedded numbers
with the property (`k_numset`), and a theorem that says what membership in it means
(`k_mem_Nat : ∀ x : ℝ, k_emb x ∈ Nat ↔ x ∈ Set.range ...`). From this theorem, the rules about the
set are theorems. A set written with `...` has the `lean` line of its shape. The shape is
`{_,...,_}` for `{a, ..., c}` and `{_,_,...}` for `{a, b, ...}`, and the places are its elements.

The form `lean SYMBOL def TEMPLATE` gives a model of a theory's own operations. It makes the
template a Lean definition (`@[irreducible] noncomputable def`), named by the symbol and the number
of arguments, and the terms use its name. So the terms stay small, and the laws of a `flat` or
`sym` operator are proved by unfolding the definition. A numeral can be mapped like a symbol
(`lean 0 ...`) where no theory of numbers gives it a type. The theory field.kurt is the example.
Its `K` is the set of the embedded reals. Its operations decode their arguments with `k_dec`, the
inverse of `k_emb`, compute in ℝ and embed the result:

    lean K def ZFSet.range (fun x : ℝ => k_emb x)
    lean 0 k_emb (0 : ℝ)
    lean _+_ def k_emb ((k_dec $1 : ℝ) + (k_dec $2 : ℝ))

The form `lean has inductive` makes the relation `has` an inductive predicate of Lean, in plain Lean
without Mathlib. Its constructors are the `use`s that conclude it, one each, named after the label
(`has.variable_zero` for "variable-zero"). A premise `A ∧ B` becomes two curried premises. So `has`
is the least relation closed under these rules, and each rule is a theorem, such as
`lean "variable-zero" intros; apply has.variable_zero <;> assumption`. Several such relations form
one `mutual` block. A `use` with the relation in a premise other than as an atom, for example under
`¬` or `∨`, is no constructor. The theory lambda.kurt is the example, with typing, `↦`, `⇝` and
`value`. The theory modal.kurt has a model of its own as its objects, Kripke semantics with
`lean Obj ((Nat → Nat → Prop) → Nat → Prop)`. The commands `kurt --lean field.kurt` and
`kurt --lean modal.kurt` prove every axiom of the theory true in its model
(doc/kurt-soundness.md §11).

#### Sets and numbers in Lean

Kurt's objects are the sets of Mathlib's model of ZFC, `ZFSet`, through `lean Obj ZFSet` of
set.kurt. A sort with a type of its own, such as `real` with `lean real ℝ` of number.kurt, is
embedded into them, as `real ⊂ set` says. The embedding `k_emb : ℝ → Obj` is a definition. It maps
each real to an ordinal, by a well-ordering, and takes its von Neumann level. It is injective by
Mathlib's theorems, so nothing is assumed. A variable, constant or binder of the sort `real` is a
real. So `∀ x ∈ Nat` ranges over `ℝ`, and `x` is a number by its places or by `default real`. Every
other object is a set. A number at the place of a set is `k_emb x`. So `1 ∈ A` becomes
`k_emb 1 ∈ A`, `{1, 2}` becomes Lean's own `{k_emb 1, k_emb 2}`, and `(1, c)` becomes the
Kuratowski pair `ZFSet.pair`. An `=` between a number and a set compares them as sets.

In set.kurt, `∈` is the membership of `ZFSet`, and `∅`, `∪`, `Pow`, `×` and `map A B`
(`ZFSet.funs`) are Mathlib's. The set `{z ∈ A | P}` is separation (`ZFSet.sep`). A part chosen
among the numbers, such as `{n ∈ Nat | n > 2}`, reads the property on the embedded numbers
(`k_lift`). A mapping applied, `f a`, is the `b` with `(a, b) ∈ f` (`k_apply`, a choice). Every rule
of set.kurt, its theorems and the rules of a set given by its elements (`$x ∈ {a, b, c} ≡ ...`) are
theorems of Mathlib. So a proof that mixes sets and numbers is checked against one model of both.
No axiom of set.kurt is read over the reals. The rules of propositional.kurt, logic.kurt and
equality.kurt are proved once for every type (`∀ {α : Type u}`), since their variables have no
sort. So "forall-elim" applies to `∀ x ∈ Nat` over the reals and to `∀ x` over the sets alike.
Without set.kurt and without a model of their own, the objects stay an opaque `Obj`. This is so for
matrix.kurt, lambda.kurt and a file of propositional logic.

The theories of numbers all read Kurt's numbers as Mathlib's reals `ℝ`, through `lean real ℝ` of
number.kurt. The sets `Real`, `Int` and `Rat` of number.kurt and `Nat` of natural.kurt extend this,
as in Kurt. The sets `Nat`, `Int` and `Rat` are the embedded casts of `ℕ`, `ℤ` and `ℚ`. So `-` and
`/` are the real ones everywhere, and `^` is the real power `Real.rpow`. The factorial `n!` is
`Γ(n + 1)` (`Real.Gamma`). It satisfies the two rules that number.kurt has, `0! = 1` and
`n! = n (n - 1)!` for every `n > 0`, and it is the factorial for a natural number.

In analysis.kurt, `abs` is `|x|`. The sum `sum i (a, b) T` is the sum of `T(b), T(b-1), ..., T(b - k)`
for the `k + 1 = ⌊b - a⌋ + 1` terms that are at least `a`, and it is `0` for `a > b`, the empty sum
("sum-empty"). The rule "sum-last" holds for `a <= b + 1`. The symbols `max` and `sup` are the
supremum `sSup` of the values, and `min` and `inf` are `sInf`. The symbol `argmax` is a choice, as
with Hilbert's ε. The symbols `lim` and `tends` are Mathlib's limit along the punctured
neighbourhoods. The point of `lim` lies in `EReal`, so that `lim n ∈ Nat ∞ T` is the limit along
the natural numbers. In continuity.kurt and derivative.kurt, `cont`, `diff` and `deriv` are
`ContinuousAt`, `DifferentiableAt` and `deriv`. In sequences.kurt, `converges` is the limit along
`atTop` of the values at `0, 1, 2, ...`, in Mathlib's `EReal`. A real limit `L` is its cast
`((L : ℝ) : EReal)`, and ∞ and -∞ are `⊤` and `⊥`. The sort `ereal` is `EReal`, embedded into the
sets by `k_embE` as a real is by `k_emb`, with ∞ and -∞ above all reals and complex numbers. In
integral.kurt, `integral` is Mathlib's interval integral. The statement `integrable` is read as
"continuous on [a, b]", because the rules make a function integrable only in this way.

The theory complex.kurt reads `complex` as Mathlib's `ℂ` (`lean complex ℂ`). A real where a complex
number is required is its cast `((x : ℝ) : ℂ)`. So `z + x` is the `+` of `ℂ`, and `x + 1` of reals
is the one of `ℝ`. The number `i` is `Complex.I`, and `re`, `im`, `conj` and `cabs` are
`Complex.re`, `Complex.im`, `starRingEnd ℂ` and `‖z‖`. Among the sets, a real is the complex number
it is. The embedding `k_embC` maps a complex number with imaginary part 0 to its real part
(`k_emb`). It maps every other one to a von Neumann level above those of the reals. It is a
definition and injective, so nothing is assumed, and `Complex` is the set of these numbers. The
complex `^` is `k_cpow`. On two reals it is the real power, since `^` is one function and a real
power is a complex one. Otherwise it is Mathlib's `cpow`. A rule about complex numbers used for
reals, such as `complex-div-self` for `x / x = 1`, is a statement about their casts. Mathlib's
tactics for casts (`norm_cast`, `push_cast`) bring them back.

#### The theories' rules as theorems of Lean

The proof of a rule in Lean is kept with the rule, in its theory:

    use $a = $b  ⇒  $a + $c = $b + $c   "add-eq"
    lean "add-eq" intros; subst_vars; rfl

A line `lean "label" TACTIC` is a line of a proof of the fact "label" of the same file. It stands at
the top level, after the fact. The tactic runs to the end of the line, `;` included, so no comment
can follow it. More lines for the same label are the next lines of the proof, and an indentation
after one space is kept. The line is only output, as `tex` is, and Kurt doesn't read the tactic.
The command `kurt --lean` writes such a rule as a `theorem` with this proof instead of an `axiom`,
with a comment `-- number.kurt:77 "add-eq": proved in Lean`. So Lean checks the theory's rules, not
only the steps of the proof. A tactic that doesn't prove the rule is an error in Lean.

The rules that a `chain` of Mathlib's relations generates, such as "chain-trans-<=/<" of
`chain = <= <`, are theorems by `linarith`. The laws of `flat` and `sym` of `+` are theorems by
`ring`. What the calculator knows of `Nat`, such as `6 ∈ Nat` (`k_calc_Nat`), follows from
`k_mem_Nat`. A `def` of a loaded file that a step uses is a Lean `def`, as are the file's own. Every
rule of the theories of numbers is proved in this way. These are number, natural, divisibility,
analysis, continuity, sequences, derivative and integral, and also complex.kurt, interval.kurt and
set.kurt. The rules of `{a, ..., c}` and `{a, b, ...}` are proved through the sets of their shapes'
`lean` lines. The rules of field.kurt and modal.kurt are proved in their models, and those of
lambda.kurt as constructors. The one exception is "integral-riemann", which is true for a continuous
function but whose proof isn't in Mathlib. The theorems that Kurt proves in number.kurt,
natural.kurt and divisibility.kurt have a `lean "label"` line too, for a proof that cites them. Those
about `⊂`, `even`, `odd`, `divides` and `coprime` unfold the `def`s of these symbols. The tactics
don't name the variables (`intros`, `‹_›`), because Kurt orders the arguments of `+`, `*` and `∧`
in its own way and names its variables by numbers. The command `kurt --lean number.kurt` writes a
theory itself, with all its rules and their proofs.

Where the proof's theories give a `lean Obj`, `kurt --lean` writes `import Mathlib` and
`abbrev Obj : Type 1 := ZFSet.{0}` with the embedding, instead of the opaque `axiom Obj : Type`. It
writes a number `2` as `(2 : ℝ)` and a mapped symbol by its template, while the other symbols stay
`axiom`s. It writes the laws of a mapped `flat` or `sym` operator as theorems by `ring`. It writes a
`calc` step by `norm_num`, then `simp`, `ring_nf`, `linarith` and `decide`. For a fact that computes
to the goal, it does the same on the fact and on the goal. What none of these tactics closes stays a
`sorry`, which Lean reports. The last line that Kurt prints is then `lake env lean FILE`, to run in
a lake project with Mathlib. Kurt's repository has one, `scripts/lean`, with Lean and Mathlib of the
version in `scripts/lean-toolchain`. Neither Kurt nor `pip install kurt-lang` needs it:

    cd scripts/lean && lake exe cache get      # once: Mathlib's prebuilt files, ~5 GB in scripts/lean/.lake
    python3 scripts/lean_check.py proof.lean   # Lean with Mathlib if the file imports it, else plain `lean`

The option `-o FILE` writes the document or the Lean file to `FILE` instead of next to the proof.
The option `-o -` writes it to the standard output, for a pipe, as in
`kurt --lean proof.kurt -o - | lean --stdin` and `kurt --markdown proof.kurt -o - | pandoc -o proof.pdf`.
Then what Kurt says goes to the standard error. A proof that doesn't check writes nothing and gives
an error with exit status 1. With `-o`, one run writes one format. Without it, `--latex --lean`
writes both files.

#### An annotated file (`--annotate`)

The command `kurt --annotate proof.kurt` writes `proof.annotated.kurt`. As above, `-o FILE` writes
it elsewhere and `-o -` to the standard output. The new file is the file as written, with the
reason of each checked line as a comment at the column of the reasons (`-r`). For the three lines
`use A implies B`, `use A` and `B` it is this:

    use A implies B                           ; without proof
    use A                                     ; without proof
    B                                         ; by 1(2)

Only comments are added, so the lines keep their numbers and the reasons name the lines of the
file. The declarations that Kurt inferred (`const A`, `prop A 0`, `real x`, §5) are not written.
Kurt infers them again when it checks the annotated file. So the annotated file is a Kurt file that
checks again, with the same result. An annotated copy of one of Kurt's own theories is not that
theory any more, so its `builtin` lines are refused, as in any file of one's own. A line with a
comment of its own keeps it, and the reason follows it (`B   ; modus ponens ; by 5(6)`). Only the
lines of the file get a reason. The lines that Kurt derives in between (`12a`) and the results of
the blocks (`15-23 by impl-intro`) don't. A `lean "label" TACTIC` line gets none, because its tactic
runs to the end of the line. Annotating an annotated file gives the same file. A line that already
ends with its reason keeps it. If the reason changed after an edit, the old reason stays and the
new one follows. A proof that doesn't check writes nothing.

## 2. Lexical structure

Kurt reads a proof one *statement* at a time. A statement takes one or more physical lines (§2.1
describes indentation and continuation). This section describes the pieces of a line: comments and
labels, symbols, numbers, strings, operator characters and the lines that the lexer reads in a
special way.

#### Comments and labels

Comments and labels are two different things, with two syntaxes. A *comment* starts with `;` and
runs to the end of the line. Kurt ignores it. A `;` inside a string is part of the string, so
`"x;y"` is a label. A `lean "label" TACTIC` line has no comment, because it takes the rest of its
line as it is, `;` included. A line with nothing but a comment is skipped like a blank line,
whatever its indentation (§2.1).

A *label* is a string written after a fact, as in `use A implies B "mp"`, `show A implies C "ac"`,
`def ... "name"` or a bare claim `Q "derived-q"`. It names the fact in Kurt's output
(`; by mp(3)` instead of `; by 2(3)`), in error messages and in `--foundation`. A label that isn't
marked `local` exports the fact to a file that loads this one (§6.1, §6.2, §8.2). A comment never
labels a fact, so `use A implies B ; mp` is an unlabelled fact.

#### Symbols, numbers and strings

A symbol (an identifier) has the form `[A-Za-z][A-Za-z0-9]*`. It may be followed by primes (`a'`,
`f''`) and preceded by `$`, `%` or `$$`, which make it a variable (§3.2). A Greek letter followed by
digits or primes is one symbol too (`λ1`, `ε'`), also as a variable (`$Γ`, `%φ`, `$Γ2`). Names of
several letters stay ASCII. Greek letters next to each other (`αβ`) are separate symbols. Numbers
are `INT` (`[0-9]+`) or `FLOAT` (`[0-9]+\.[0-9]+`) literals. Strings are written `"..."`, without
a way to escape a quote inside them. They are used for labels (`use ... "my-label"`) and for some
keyword arguments that take an operator symbol as text (`notation _+_ 20 20`).

#### Operator characters

Besides letters and digits, `(`, `)`, `{`, `}`, `[`, `]` and `,` are always symbols of one
character. They never stick to each other or to anything else, so that a pair of brackets declared
by a theory works next to other punctuation without a space. A trailing `...}` is two tokens, `...`
and `}`. A run of characters from `.:=+-*/#&^'∈!<>|_~` forms *one* symbol instead. This class
contains no brackets. So declaring `!=` gives a single operator of two characters, and `!!` written
without spaces is one symbol `!!`, not two `!` tokens. There is one exception: `-∞` (a `-` right
before `∞`) is one symbol, the minus infinity of sequences.kurt, not `-` applied to `∞`. With a
space, `- ∞` is two symbols. The symbols `∃!` and `⁻¹` are one symbol each too. The transpose `ᵀ`
(a modifier letter) is a symbol of its own, so `Aᵀ` is `A` and `ᵀ`.

All other characters are symbols one character at a time. These are the characters of the Unicode
categories `Sm` (mathematical symbols such as `⋈ ⊗ ∮ ∈ ≤`), `So` (other symbols: arrows, `⊕ ↪ ⊢`,
also emoji), `Sc` and `Sk` (currency and modifier symbols). They are also the letters of the blocks
for mathematics, the Letterlike Symbols (`ℝ ℂ ℓ`) and the Mathematical Alphanumeric Symbols
(`𝒜 𝔸 𝐀`). Such a character means nothing until it is declared, with `notation _⋈_ 50 50`, `alias`
or `tex _⋈_ \bowtie`. Otherwise its first use makes it a constant, as for any new name. The common
ones have a shortcut for typing (§2.2: `\bowtie`, `\otimes`, `\oplus`, ...). Any other one is typed
or pasted.

Letters of other scripts, digits other than ASCII, combining marks and invisible characters are a
lexing error. A Cyrillic `а` must not be a second `a`, so names stay ASCII and Greek. Before a line
is scanned, Kurt normalises it to the Unicode form NFC. So a symbol typed as a base character and a
combining mark is one character, and `=` followed by U+0338 is `≠`. Kurt doesn't use NFKC, which
would turn `ℝ` into `R`. A character that looks like an ASCII one is a symbol of its own. These are
`−` (U+2212, the minus sign), `∕`, `∶`, `∗` and the fullwidth `＋ ＝ ＜ ＞ ｜ ～`. Its first use as a new
symbol gives a warning that names the ASCII spelling. With `--strict` it is an error, as for the
notations of other languages. In a LaTeX export, a symbol without a `tex` declaration is written as
the character itself, which needs a Unicode engine (`xelatex`, `lualatex`). A `tex` declaration
avoids this.

#### Lines that the lexer reads specially

The lexer reads a line that starts with `load` in a special way. Everything after `load` up to a
`;` or the end of the line is a list of file names, separated by commas, quoted or bare. It is not
parsed as an expression. So `load propositional, equality` and `load "my-theory.kurt"` both work,
although `"my-theory.kurt"` is not a valid symbol. The same holds for `save`. The lines
`tex SYMBOL ...` and `lean SYMBOL ...` take the rest of the line as it is, as LaTeX or Lean text
(§1), up to a comment. A line `lean "label" ...`, a line of a proof in Lean, takes all of it, `;`
included, so such a line has no comment.

### 2.1 Statements, indentation, and line continuation

A statement can span more than one physical line. If a line ends in the middle of an expression,
Kurt reads the next line as its continuation, without a marker. Indentation matters, in a file and
in the shell alike (§9). The rules are these:

- *The indentation of a line* is the number of its leading spaces. A tab moves to the next multiple
  of four, as Python's `expandtabs(4)` does. So `⇥` and `␣␣⇥` are both 4, and `␣␣␣␣⇥` and `⇥⇥` are
  both 8. No option or environment variable changes this, or the width of a block. The option
  `-r N` (§1) sets only the column of the reasons in Kurt's output.
- *A block* opens with `proof`, `assume`, `case`, `let`, `pick`, `sandbox` or `expect` (§7, §9).
  The next line must be indented more than the opening line, by any number of spaces. Kurt's own
  output and the shell use 4. That indentation is the block's, and every further line of the block
  has exactly it. A line indented less closes blocks until its indentation is that of an enclosing
  block. It must match one exactly, or Kurt says "does not match any previous block". A line
  indented more without a block opening before it is an error ("unexpected increased
  indentation"), except for the continuation lines of a chain (§4.6).
- *A blank line*, or a line with nothing but a comment, may stand anywhere, at any indentation,
  also deep inside a nested block. It is skipped and not measured, so it never closes a block. A
  comment at the end of a line (`assume A ; the premise`, `qed ; done`) changes nothing either.
- *A statement continued* over several lines is read as one statement. Such a line ends inside
  brackets or after an operator, as `use (A implies` followed by `B)`. The indentation of its
  continuation lines doesn't matter, and a blank line or comment line inside it is skipped.

The file proofs/debug/indentation-widths-and-tabs.kurt shows these rules, and
proofs/errors/layout.kurt has the errors.

### 2.2 LaTeX-style input shortcuts (interactive shell only)

Unicode symbols are hard to type on most keyboards. So in the interactive shell, before a line is
scanned, Kurt replaces LaTeX-style commands by their Unicode symbol. These are the commands:

- `\forall` → `∀`, `\exists` → `∃`, `\implies` → `⇒`, `\invimplies` → `⇐`,
- `\and`, `\or`, `\not` (or `\neg`), `\iff`, `\equiv`, `\top`, `\bottom` → `∧`, `∨`, `¬`, `⇔`, `≡`, `⊤`, `⊥`,
- `\in`, `\notin`, `\ni`, `\subset`, `\subseteq`, `\supset`, `\supseteq`, `\cup`, `\cap`,
  `\setminus`, `\complement`, `\emptyset`, `\to`, `\mapsto`, `\leadsto`, `\circ`,
- `\times`, `\cdot`, `\langle`, `\rangle`, `\perp`, `\infty`, `\leq`, `\geq`, `\neq`, `\sim`,
  `\approx`, `\prec`, `\preceq`,
- `\inv` → `⁻¹`, `\T` → `ᵀ` (the transpose), `\N`, `\Z`, `\Q`, `\R`, `\C` → `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`,
- `\box`, `\b`, `\diamond`, `\d` (modal logic), `\vdash` → `⊢`, `\star` → `⋆` (group.kurt),
- the other symbols of §2 (`\bowtie`, `\otimes`, `\oplus`, ...) and the full Greek alphabet
  (`\alpha`, `\Gamma`, ...).

The standard LaTeX names work too: `\le`, `\ge`, `\ne`, `\lnot`, `\land`, `\wedge`, `\lor`, `\vee`,
`\Rightarrow`, `\Leftrightarrow` and `\bot`. The replacement happens only for lines typed at the
interactive prompt, not when Kurt reads a `.kurt` file. A saved proof file must contain the Unicode
characters themselves, or the ASCII words. Every symbol of Kurt's theories has such a word, such as
`union` for `∪` (§4.7), and a file's own symbol gets one with `alias`.

## 3. Terms, symbols, and their roles

Every parsed term (`Expr` in the implementation) is either a leaf or an operator applied to one or
more terms. A leaf is a single symbol, number or string. There is no separate syntax for
statements. A term *is* a formula once Kurt has checked that it is a statement (§5). This section
describes how a function is applied, which symbols are constants and which are variables, and which
line declares what.

### 3.1 Function application is just an infix operator

Space is an infix operator, declared in the core `minimal.kurt` (§8.1). So `f x` means "`f` applied
to `x`". A symbol without an `arity` is curried, and `f x y` is one call, `(f x y)`. So `f x` is no
subterm of it that a rule could rewrite. The term `(f x) y` is a different term, `f x` applied to
`y`, and so is `f(x)(y)`. Brackets written directly after a term are read from left to right, so
`F(h)(a)` is `(F(h))(a)`, a functional applied to a function and then to a point. A rule about
`$g($x)` therefore takes `f(x)` for `$g` in `f(x)(y)`.

With a declared `arity` (§4.3), `f` takes that many arguments, and further ones apply to the
result. With `arity f 2`, `f x y z` is `(f x y) z`, and `(f x) y` is an error because `f x` lacks an
argument. So a forgotten argument or a misplaced bracket is caught. The term `f(x, y)` is something
else: `f` applied to one argument, the pair `(x, y)` (§4.3). Where a theory applies a function in
steps as a term of its own, as in the lambda calculus, it writes application as an operator
(lambda.kurt). A symbol next to a symbol is always application by space. This is why `not A` works
although `not` is declared as a `prefix` operator.

Function application binds more tightly than every other operator, as in mathematics. So `f x + y`
and `f(x) + y` are `(f x) + y`, and `s n in Nat` is `(s n) in Nat`. Parentheses only group, so
`f(x)` is the same as `f x`, with one difference. A bracket written directly after a symbol, without
a space, makes one term that binds more tightly still. So `inv det(A)` is `inv (det A)`, while
`inv det (A)` is `inv det A`, the symbol `inv` with the two arguments `det` and `A`. In the
condition of a binder, `∀ $x ∈ Perp(M) Q($x)` reads `Perp(M)` as one term. Brackets written one
after the other are read from left to right, so `f(a)(b)` is `(f(a))(b)`, as for a mapping that
returns a mapping. The term `f(a, b)` is `f` applied to the pair `(a, b)`, a mapping on `A × B`.
The term `f a b` is a symbol with two arguments (`arity f 2`).

### 3.2 Constants vs. variables

Every symbol in a formula is either a constant or a variable. Before its first use, a symbol with
only a declaration of its shape or type, such as `infix`, `arity` or `prop`, is neither yet (§3.4).

A *constant* is one fixed object. It is declared with `const x`. A constant is also introduced by
`let`, `pick`, `def` and `brackets`, and by the first use in a formula of a symbol that isn't a
variable, one without a sigil and without `var`. After `use P c`, for example, both `P` and `c` are
constants. The declaration `prop` only records the statement places of a symbol (§5), not whether it
is a constant. Kurt shows such a first use as an ordinary declaration in the output
(`const P ; added constant`), also when the symbol already had a declaration of its syntax or type
such as `infix P ...` or `prop P`. A symbol that was never declared is often a typo. With
`--strict` (§1), it is an error. For the usual slips Kurt gives a warning at the line that names the
Kurt spelling or the theory. These slips are a notation of another language (`!=`, `->`, `<=>`,
`:=`, `by`) and a symbol that a theory of Kurt declares (`≤` needs `load number`). With `--strict`
the warning is part of the error.

A *variable* may stand for any object. It is declared with `var x`. Once the role of a symbol is
fixed on a level (§9 describes blocks and levels), it cannot change on that level. Declaring
`const x` and then `var x` fails, and so does the reverse. A symbol that is a constant inside a
block can be an undecided symbol outside it, once the block closes and its constants go out of
scope.

A `var` needs no `let` in a proof. A `show` about declared variables is a claim for all of them, and
its proof works with them as they are. The keyword `let` is for a fresh object, like a `const`
(§9.2). After `var x, y`, the claim `show x > y implies not x = y` is proved by `assume x > y`,
`assume x = y` and so on, directly. The regression test is `proofs/debug/var-needs-no-let.kurt`.

A sort may stand before the names. The declaration `var real x, y, z` declares the variables `x`,
`y` and `z` and gives them the sort `real`. It is `var x, y, z` followed by `real x, y, z` (§5.2). In
the same way, `const real c, d` is `const c, d` and `real c, d`. Only this plain form is allowed: a
sort in front of the list, with no places. The line `real x 0` is the sort line of §5.2 itself.

Kurt handles variables and constants by five rules:

- *A variable stands for anything.* A `use`, `def` or `todo` with a variable in it is a *schema*,
  which the search instantiates by matching. So `use $a = $a` gives `c = c` for every term `c`. A
  variable is written with a sigil, `$x` for a term and `%A` for a formula, or as a plain name
  declared with `var x`, which means the same. The theories write `var n, m` and then
  `use n + 0 = n`, as a textbook would. Kurt shows the schema it reads from such names. After
  `var x`, the line `use ∃ z (R z x)` gives `; schema: ∃ z (R z $x)`. Kurt warns when a `use` only
  relates declared variables, since `use a <= b` with `var a, b` says that every number is below
  every number.
- *A constant stands for one object.* The declaration `const c` declares it. The keywords `let`,
  `pick` and `def` introduce one, and so does the first use of an undeclared name.
- *Inside a block, a variable can be held fixed.* The line `let x` makes `x` an arbitrary but fixed
  object for the block. Here `x` is a new name or a declared `var x`. The line `let $x` is a type
  error, since a `$` name is always a variable. Closing the block gives the `∀` (§9.2). The
  variables of an assumption are fixed inside it in the same way. In `assume P $x`, `$x` is one
  object throughout the block.
- *`load` exports no variable.* The `var n` of a loaded file stays its own, and its schemas arrive
  with internal variables (`$$07`). So the loader's `n` is free for anything. A declared `var` of the
  loader can't be a constant of a loaded file, or the other way round (doc/kurt-soundness.md §7).
- *Variables are never a value of each other's binders.* A `$T` under a binder over `$i` stands for
  a term that doesn't depend on `$i`. The exception is a rule that uses `$T` only under that binder
  or with a substitution for `$i`, as in `sum $i ($a, $b) $T` (doc/kurt-soundness.md §8.10).

Kurt has variables with plain names as well as variables with a sigil, so that theories and proofs
read like mathematics. The warning above and the output `; schema:` show how such a line is read.
A variable written with a sigil is a variable by its name alone, everywhere, without a declaration:

| sigil | the variable | example |
|---|---|---|
| `$x` | a term variable: stands for any term (an object) of its sort | `use $a = $a` |
| `%A` | a statement variable: stands for any statement | `use %A and %B implies %A` |
| `$$x` | a polymorphic (polysorted) term variable: the bound variable of a rule for a binder over any sort (§5.2) | logic.kurt's `∀ $$x %A ⇒ sub $$x $a %A` |

There are two kinds, `$` and `%`, because a statement is not an object (§5.1). A term and a
statement are never the value of the same variable, so the sigil says which one a variable stands
for. The sigil `$$` is a `$` that isn't tied to one sort.

A term variable has a sort like every symbol (§5.2). The variable `$x` ranges over the objects of
its sort and of the smaller sorts, and the sigil doesn't say which sort this is. The sort comes from
a declaration (`real $x`, `var real x`, `set $A`), from a place of an operator where the variable is
used, or from `default real` of the file. In `$x + 1`, `$x` is a number. In `$x ∈ $A`, the left side
takes an element of any sort and the right side a set. Without any of these, the sort is `any`, the
sort of all objects, so `$x` is any object. A statement variable `%A` has no sort, since it is not
an object.

The variable `$$x` is the one exception, a variable without a sort of its own. A rule with a binder
`∀ $$x ...` is *polymorphic* (polysorted). Each use of the rule takes the sort of the binder it is
matched with, such as `∀ n (...)` over the numbers or `∀ A (...)` over the sets, once per use. So
the rule can't mix two sorts. For this reason, `$$x` may occur only in its binder, in `sub`s and as
a side of `=`. There is no other sigil, and `@x` is a scanning error. A plain name declared with
`var` is a variable too, a term variable, or a statement variable with `prop` (§5.1).

Symbols that start with `$` or `%` are always variables. The declaration `const $x` is an error
("symbol `$x` starts with `$`, so it is always a variable and can not be declared a constant").
The declaration `var $x` is accepted and changes nothing, and a `$x` never becomes a constant by
its first use. These symbols are there to write *axiom schemas* in `use` lines. In them, `$x` stands
for any term, as in `use $a = $a`, and `%A` for any statement, as in `use %A and %B implies %A`.
Mixing them up is a type error (`$A implies $A`). No step gives a `$` variable a formula as its
value, or a `%` variable a term. The search refuses this, and the kernel checks it again. The
keyword `let` fixes a term only, so `let %A` is a type error. A statement variable needs no `let`.
In a proof it stays the same statement, and an `assume` holds it fixed in its block (§5.1). Every
`.kurt` theory file under `src/kurt/theories/` uses `$` variables and `%` variables.

### 3.3 What "new" means

Most symbols need no declaration. So `const`, `var` and `prop` are mainly there to be explicit and
to catch typos. Declaring the same symbol again raises an error, except that a repeated `var x` is
accepted and changes nothing. The declarations also control what "new" means for the keywords that
require a fresh symbol: `def`, `let`, `pick` and `brackets`.

### 3.4 Who declares what: the rules in one place

Most symbols are declared by using them. The table says what each kind of line does to a symbol:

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

Six further rules complete the table:

- *The statement places come from the first use* (§5), unless `prop` declares them. A symbol at a
  statement place is a statement, so `use P a` makes `P` one and `a` not. An operator whose
  arguments are statements gets these places. Kurt reports each inferred signature as a valid
  declaration, such as `prop P 0 ; added statement places`, before the line that uses the symbol
  first. Written there in the file, these lines declare the same.
- *Declare before the first use.* After the first use, `const`, `var`, `prop`, a user sort,
  `arity`, `infix`, `prefix` and `postfix` for that symbol are errors ("already used in a
  formula"), because the formula was read with what was known then.
- *Syntax and meaning are separate.* Fixity, arity, `prop` and the optional sorts say how a symbol
  is parsed and typed. They don't decide whether it is a constant or a variable. The declarations
  `binder`, `flat`, `sym`, `chain` and the bindings of the calculator do decide. Their behaviour
  belongs to one fixed operator, so Kurt makes it a constant and prints the implied declaration. A
  variable operator may still have fixity, arity and statement places, as the schematic `⋆` of
  `group.kurt` has.
- *The variable of a binder.* Without a condition, `∀ x (...)` binds `x`, a new name or a variable,
  which doesn't become a constant. The bound variable is written as a plain name, as in
  `∀ x (x = x)` and `∃ x > 0 P(x)`. It needs no declaration and no sigil. A `$` on it, as in
  `∀ $x ($x = $x)`, is accepted but not needed. The sigils `$` and `%` are for the *free* variables
  of a rule (`use $a + 0 = $a`, `use %A ⇒ %A`), where they mean "for any term" or "for any
  statement". A free plain name is a constant. With a condition, the binder binds the first symbol
  of the condition, as written, that is new or a variable and not bound by an enclosing binder. This
  is `x` in `∀ x > 0 (...)`, `x` in `∀ c < x (...)` with a constant `c`, `$x` in `∀ (P $x) (...)`
  with a predicate `P`, and `x` in `∀ (0 < e) (∀ (e < x) ...)`. Kurt decides this when it reads the
  line and stores it with the condition (§4.4). So the binder binds the same variable for the rest
  of the file, also when a block closes and its constants are free again. A condition without such
  a symbol is an error ("has no variable to bind").
- *`load`* brings the symbols that the exported facts need, and the symbols that the file declares
  at its top level without `local` (§8.2), with their declarations.
- *`--strict`* (§1) keeps all these rules but one. The first use of a symbol that wasn't declared
  at all, neither by a line of the table nor by an earlier use, is an error and not a new constant.
  A declaration like `prop Q` or `notation _⋆_ 50 50` counts. Strict mode also refuses `use`,
  `todo`, `flat`, `sym` and `builtin` outside the trusted theories, and a `chain` there needs its
  rules proved (§4.6).

Four rules sum up variables, constants and binders:

1. *A variable is ad hoc or declared.* The names `$x` (a term), `%A` (a statement) and `$$x` are
   variables by their name and need no declaration. A plain name is a variable after `var x`. A
   plain name that is neither declared nor a variable is a constant from its first use in a formula.
2. *`let` and `pick` introduce a constant, and take only a new symbol.* The name is new, never used
   as a constant, or a declared `var x`, which becomes a constant of the block. They refuse an
   existing constant ("already a constant and can not be declared freshly again"), a name that an
   enclosing `assume` fixed, and an ad hoc variable. So `let $x`, `let %A` and `pick $x with ...` are
   type errors, because a `$` or `%` name is always a variable, as `const $x` is an error. A claim
   with free `$` variables needs no `let`. They are one arbitrary object in its proof, and so is a
   `var`. The keyword `pick` works like `let`, and `pick x, y, z with F` picks several witnesses
   (§9.3).
3. *A binder binds a variable or a new symbol, never a constant.* The binders `∀ x`, `sum i` and
   `lim v` bind a plain name that is new, a declared `var`, or a `$x`. A new name needs no
   declaration and stays undeclared. A constant is refused ("first arg of binding operator must not
   be constant ... give the bound variable another name"). Names fixed by an enclosing block (`let`,
   `pick`, `assume`) count as constants there.
4. *`sub $x $a A` is a binder over `$x` with three more rules.* Its first argument must be a
   variable (`$x` or a declared `var x`), not a new symbol. It is written only in `use` and `def`.
   In a claim, one writes the result of the substitution. And it is never nested.

The lesson `tutorial/20-constants-variables-and-declarations.kurt` shows these rules one at a time.

## 4. Building the grammar

Kurt's grammar is not fixed. Kurt reads with a Pratt (TDOP) parser whose table is filled from
declarations in Kurt source. The core (minimal.kurt) declares only grouping `( )`, the comma
`"_,_" 5 4` and application, the space `"_ _" 90 90`. The declarations fall into four groups:

| group | keywords | examples |
|---|---|---|
| how a symbol is written | `notation` (§4.1-§4.3); its short forms `infix`, `prefix`, `postfix`, `brackets`, `arity` | `notation _+_ 60 60`, `notation -_ 72`, `notation {_}`, `notation _:_→_ 25 25`, `notation f__`, `notation g(_,_)`, `notation sum_(_,_)_ 65` |
| what it means | `binder`, `nested` (§4.4), `flat`, `sym` (§4.5), `chain` (§4.6), `alias` (§4.7), `const`, `var`, `prop`, the sorts (§5), `builtin` (§10) | `binder sum`, `nested forall`, `flat +`, `chain = <= <`, `alias ⇒ implies`, `prop _<_ 0`, `real _+_ 0 1 2`, `builtin _iff_ equivalence` |
| how it is read and translated | `inline` (§6.2), `tex`, `lean` (§1) | `inline $a > $b iff $b < $a`, `tex _/_ \frac{$1}{$2}`, `lean _+_ $1 + $2` |
| asking what is declared | a keyword alone, `syntax`, `theory`, `info`, `help`, `parse`, `tokenize` (§4.8, §4.9) | `notation`, `syntax -`, `syntax _-_`, `theory sum`, `info four`, `help binder` |

Three rules hold throughout:

- *A shape is written without spaces*, with a `_` for each argument and a binding power for each
  hole at an end of it. So `_+_` takes two powers, `-_` one and `{_}` none. A function symbol is
  declared by its arguments, as `f__` (`f a b`) or as `g(_,_)` (`g(a, b)`, one argument, a pair).
  Its last argument may get a power, which only a binder reads.
- *The short forms take the token only.* So `infix + 60 60` is `notation _+_ 60 60`, and
  `arity f 2` is `notation f__`. The theories write `notation` for every symbol, also for function
  symbols (`notation Icc__`, `notation iota_`). The short forms remain for a file of one's own.
- *A declaration about a symbol names it by its shape*, as declared (`prop _<_ 0`,
  `builtin -_ negate`, `tex g(_,_) ...`), since a token alone may be two operators (`_-_` and
  `-_`). The declarations `flat`, `sym`, `chain`, `binder`, `var` and `const` also take the token
  (`flat +`, `binder sum`, `var ⋆`, `const f`), where it can only mean one symbol. For `var` and
  `const`, a token of two shapes is an error that names them: `var -_`, `var _-_` or both. Kurt
  prints `var` and `const` lines by the shape. After `notation _⋆_ 70 70`, `var ⋆` is shown as
  `var _⋆_`, and after `arity f 2`, `const f` is shown as `const f__`.

The keyword `notation` says how a symbol is written, and the other keywords say what it means. So
the power of a binder's body is a part of its notation (`notation forall__ 17`), and
`binder forall` adds only the binding.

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

An operator is declared by its *shape*, the operator with a `_` for each argument, written without
spaces. The shape says where the arguments go. The numbers after it are its binding powers, one for
each hole at an end of the shape. So an infix operator has two, a prefix or postfix operator one,
and brackets none, since their hole lies between two tokens. A token that can't be written bare is
written in a string, as minimal.kurt does for the comma and the space: `notation "_,_" 5 4` and
`notation "_ _" 90 90`. A list separated by commas declares several shapes in one line, as in
`notation _+_ 60 60, _-_ 60 60`. These are examples from the theories:

    notation _implies_ 13 12      ; minimal.kurt: right associative (13 > 12), `A ⇒ B ⇒ C` is `A ⇒ (B ⇒ C)`
    notation _and_ 16 16          ; minimal.kurt: left associative (equal powers)
    notation not_ 18              ; propositional.kurt: a prefix operator
    notation _^_ 75 74            ; number.kurt: `2 ^ 3 ^ 2` is `2 ^ 9`
    notation _! 82                ; number.kurt: the factorial
    notation {_}                  ; set.kurt: the curly brackets of `{a, b}`
    notation _:_→_ 25 25          ; set.kurt: `f : A → B`, a mixfix shape

Binding powers control precedence and associativity. For an infix shape, `lbp > rbp` makes the
operator *right* associative, and `lbp == rbp` makes it left associative (`a - b - c` is
`(a - b) - c`). A `flat` operator (§4.5) collects all its arguments anyway. The same token may have
a prefix and an infix shape, `-_` and `_-_`. These are two symbols, the inverse and subtraction,
each with its own laws. Other pairs of shapes of one token are an error, such as `_!` next to `_!_`,
because after `n !` the parser could not tell whether an argument follows. Fixity alone does not
make a symbol a constant or a variable.

A file declares shapes, not tokens. Two theories may share a token in different shapes. The `M : A`
of lambda.kurt is the shape `_:_`, and the `f : A → B` of set.kurt is the shape `_:_→_`. The two
theories can be loaded together (§8.2).

A declaration about an operator names its shape. The declarations `lean`, `tex`, `prop`, `builtin`
and the sort lines name an operator by its shape, as in `lean _+_ $1 + $2`,
`tex _/_ \frac{$1}{$2}`, `prop _<_ 0`, `builtin -_ negate` and `real _+_ 0 1 2`. The token alone may
be two operators (`-` is `_-_` and `-_`), so the token alone is an error that names the shape. A
function symbol is named by its shape too, as in `tex f_ f($1)` and `prop even_ 0`. The line
`tex f f($1)` is an error that names `f_`. A function symbol with a shape of its arguments is named
as it is declared, as in `tex g(_,_) g($1)` and `lean sum_(_,_)_ ...`, and `g_` is an error that
names `g(_,_)`. A name without arguments stays a name (`tex alpha \alpha`), and a pair of brackets
is named by its left bracket. The declarations `flat`, `sym` and `chain` take an infix operator by
its token or its shape (`flat +`, `flat _+_`), since there it can only mean the infix one.

A shape with at least two fixed tokens declares a *mixfix* symbol, written around its arguments.
Examples are `notation _:_→_ 25 25` (set.kurt) and `notation if_then_else_ 5`. Its term is the
shape applied to the arguments, so `f : A → B` is the term `_:_→_` of `f`, `A` and `B`. The first
fixed token starts the symbol. After a hole it is read like an infix operator, with the left power
`L`, and otherwise like a prefix operator. A hole between two fixed tokens is read up to the next
fixed token, as inside brackets. A hole at the end is read with the right power `R`. The next fixed
token ends a hole only at its own depth, since the parser keeps a stack of the tokens it expects.
Inside round brackets the token is read as what else it is, for example an operator given by an
`alias` (`alias | divides` beside the `{_|_}` of set.kurt).

The later fixed tokens of a mixfix shape are new symbols, but they are not symbols of their own. So
`A → B` alone is an error that names the shape. A shape may start with a left bracket and end with
its right one, as in `notation {_}, {_|_}`. It is read with the brackets, part by part. After `{`,
a `}` ends `{}`, and otherwise a hole starts, which `}` or `|` ends. The theory set.kurt reads
`f : A → B` as `f ∈ map A B` with an `inline` (§6.2), and `to` is the ASCII name of its `→`
(`f : A to B`). In an editor (`kurt --lsp`), the hover on a fixed token says the shape, where it is
declared and, with an `inline`, how it is read (`f ∈ (map A B)`).

The short forms `infix + 60 60`, `prefix - 72`, `postfix ! 82` and `brackets [ ]` are the same as
`notation _+_ 60 60`, `notation -_ 72`, `notation _! 82` and `notation [_]`. They take the token
only, so `infix _-_ 90 90` is an error, because the shape goes with `notation`. There is no keyword
`mixfix`, since a mixfix shape needs more than a token, as in `notation _:_→_ 25 25`.

The keyword `notation` alone lists every declared notation. The keywords `infix`, `prefix`,
`postfix` and `brackets` alone list those of one kind. The keyword `arity` alone lists the function
symbols declared by their number of arguments, without those like `g(_,_)`. Each line is printed as
it would be declared (`notation _+_ 60 60`), across all open levels. The command `syntax :` or
`syntax →` finds a mixfix declaration by one of its fixed tokens. The other keywords for properties
(`const`, `var`, `sort`, `prop`, `binder`, `nested`, `chain`, `flat`, `sym` and `alias`) list in the
same way. The keyword `builtin` alone lists the roles and the bindings of the calculator, without
locations. The keyword `default` alone prints the file's default sort, or `; no default sort`. The
comment of every listed entry gives its level and the source location that set that property, as
in `; level 1, natural.kurt:20`. Kurt shows the base name of a file, and the path where two loaded
files have the same base name. The declarations of the core have no source line, so they show only
their level.

### 4.2 Brackets

    notation L_R            ; e.g. notation ⟨_⟩, notation [_]

A shape of two tokens around one hole, without powers, declares a new pair of brackets. Only Kurt's
own pair `(` `)`, declared in this way in `minimal.kurt` as `notation (_)`, is pure grouping that
disappears. So `(A)` is `A`. Any other pair of brackets that you declare stays in the term as an
operator. So `[A]` is a term whose operator is an internal name made of `[` and `]`, and not `A`.
The commands `parse` and `format sexpr` show this operator as `[]`. Inside brackets, `a, b` is a
list, as in `⟨a, b⟩` for a scalar product (`notation ⟨_⟩`, in the shell `\langle` and `\rangle`).
Brackets of one's own are meant to carry a meaning, given by `arity`, `prop` and `use` axioms about
the resulting operator. They are not a second kind of parentheses. The two brackets become
constants. A later declaration `prop LEFT ...` or `builtin LEFT ...` applies to the whole bracket
expression, and listings print the declaration, `notation ⟨_⟩`.

### 4.3 `arity`

    arity SYMBOL N         ; e.g. arity f 2:         f a b      (the same as `notation f__`)
    notation SYMBOL SHAPE  ; e.g. notation g(_,_):  g(a, b), one argument, a pair
                           ;      notation sum_(_,_)_:  sum i (0, n) f

The declaration `arity SYMBOL N` says that `SYMBOL` is a plain function or predicate symbol, not an
infix, prefix or postfix operator. It takes `N` arguments by application with a space. So `f a b`
is one call, `(f a b)`. The declaration `arity f__ 2` is an error, since `arity` takes the name. A
`notation` says more, the shape of the arguments, written as the symbol is used. A `_` stands for an
argument and `(_,_)` for a tuple of two, also nested as in `((_,_), _)`. The declaration
`arity g (_,_)` is an error that names `notation g(_,_)`. Kurt checks each use, so `g(a)` and
`g(a, b, c)` with `notation g(_,_)` are errors ("`g` takes `g(_,_)`"). A variable may stand for a
tuple (`g($p)`). The declaration `notation g(_)` is an error that names `notation g_`, since a tuple
has at least two elements.

A symbol without a declared arity is *unchecked*, with the arity 0. It takes all the arguments that
follow it, curried, and nothing checks them (§3.1). A symbol that is already an operator (infix,
prefix or postfix) or a bracket can't get an `arity`. Their arities, 2, 1 and 1, are implicit and
fixed. An arity can't be set again once it is declared.

The theories follow a convention, which is not a rule of the language. A function of numbers takes
its arguments one after the other, as `Icc a b` and `lim v a T` (`notation Icc__`). A structure or a
relation between objects takes a tuple, as `coprime(a, b)`, `group(G, _⋆_, e, ι_)`,
`hassize(A, n)` and `injective(f, A)` (`notation coprime(_,_)`). A theory fixes the arity of its
symbols, and a file that loads it can't declare another one. So a use in the other form is an error
that names the right form (`write coprime(a, b)`, `write Icc a b`).

Round brackets group, so `f(x)` is `f x`, `((a))` is `a`, and `f(x) = x * x` reads as usual. Round
brackets around a list make a tuple, a term of its own. So `(a, b)` is a pair, `(a, b, c)` a triple,
and `(a, (b, c))` a pair whose second component is a pair. So `g(a, b)` is `g` applied to one
argument, the pair, and never `g a b`. Without round brackets, `a, b, c` is a list. It gives the
elements in `{a, b}` or `⟨a, b⟩`, or the formulas of `use A, B`. The term `{(a, b)}` is the set with
one element, the pair. Binders (`sum`, `∀`, ...) take their arguments as written, as in
`sum i (0, n) f` with the pair `(0, n)`. A `def` defines a function of a tuple by its components, as
in `def f($x, $y) = ...`. Tuples are free, so two are equal only if their components are. So this
definition is conservative (doc/kurt-soundness.md §8.14).

#### An operator with its holes

The forms `_+_` (infix), `-_` and `not_` (prefix) and `_!` (postfix) write an operator with a `_`
for each argument, and so do `_∧_` and `_implies_`. Alone, such a form is the operator itself, as
the argument of an operator parameter: `group(G, _⋆_, e, ι_)`, `group(R, _+_, 0, -_)`. It says the
operator's shape, so the `-` of `-_` is the prefix one, and that of `_-_` the infix one. A function
symbol is passed with its holes too, as `const` prints it: `inv_` for `arity inv 1` and `g__` for
`arity g 2`. Its arity must be declared before. Its bare name there, as in
`group(R, _+_, 0, inv)`, is a type error that says to write `inv_`. The form `g_` for a `g` of two
arguments is a parse error that names `g__`. The form with holes is also the one argument of a
function symbol, so `zeroprop P_` and `zeroprop(P_)` pass `P` (`def zeroprop P_ iff P 0`). A function
symbol as an argument is printed with its holes, as in `zeroprop ev_`.

An operator is not an object (§5.3). Elsewhere, `_+_` or a bare `f` is a type error. A shape names
an operator, in a declaration or as the argument of a parameter, and it is not applied. So
`_+_(a, b)`, `_+_ a b`, `-_(a)`, `not_(P)` and `g_(a)` are type errors that say to write the
arguments into the holes: `a + b`, `- a`, `not P`, `g(a)`. The shape must be declared. The form
`_not_` is an error, since `not` is prefix and is written `not_`. An operator that no loaded theory
declares is no operator. So `_<+>_` gives a ParseError that says to `load` its theory or to declare
it. Only the written form is new. The stored term is the same, and the symbol keeps its name `+`.
An `_` in other places, as in `notation g(_,_)`, means what it meant before.

An operator can also be a variable, as with `var ⋆` and `notation _⋆_ 70 70`. Then `$a ⋆ $b` in a
rule matches `x + y` as well as `a ⋆ b`, by the rules of the operator it stands for, such as
`flat` and `sym` (§5.4 and `group.kurt`). The operator alone in round brackets, `(⋆)` or `(+)`, is
an error, because it doesn't name the shape. The form `(-)` could be the inverse or subtraction. The
message names the form with holes. Kurt prints an operator in its form with holes, in the shape it
was written in.

A relation as a parameter works in the same way. It is a variable with a statement as its result,
declared with `var R` and `prop R 0`, and written `R(x, y)`. With `notation _R_ 20 20` it can also
be written `x R y`, which matches `x < y` or `x ∈ y`. An example is
`def reflexive(_R_, $A) ⇔ ∀ x ∈ $A (x R x)`, used as `reflexive(_<=_, A)`. The form `$R(x, y)` is a
term, not a formula, since a `$` variable stands for a term. The symbols `~`, `∼` (`\sim`), `≈`
(`\approx`), `≺` (`\prec`) and `≼` (`\preceq`) are free for relations of one's own. Names may end in
primes (`a'`, `f''`), and a Greek letter may have digits (`λ1`).

Empty brackets such as `()` and `{}` are allowed and parse to nothing. This matters only directly
after a symbol of arity 0. There, `f()` is the same term as `f`, as `()` means "no arguments" in
mathematics. Directly after a symbol with a declared arity of 1 or more, `f()` is an `EvalError`
("empty brackets `()` cannot supply an argument for `f`, which needs N argument(s)"), since empty
brackets can't supply an argument. With set.kurt, `{}` alone is the empty set `∅` (§4.7).

### 4.4 `binder`

    binder SYMBOL            ; e.g. binder sum, after notation sum_(_,_)_ 65: the power of the body is a part of the notation
    nested SYMBOL, ...       ; e.g. nested forall, exists: the variable may be a list (below)

The declaration `binder SYMBOL` makes `SYMBOL` an operator that binds a variable. Its first
argument is a bound variable for the rest of the expression. With the forms below, it may also be a
condition, a statement whose free variable is the one being bound. The quantifiers `forall` and
`exists` are declared in this way in `logic.kurt` (`notation forall__ 17, exists__ 17`,
`binder forall, exists`), together with their roles (`builtin forall universal, ...`, §8.1) and
their axioms ("forall-elim", "exists-intro").

A binder applied with a space must already be a function symbol of at least two arguments, as in
`notation all__ 17`: the bound variable and at least one more argument. An infix operator may be a
binder instead. Its left operand contains the condition, and its right operand is the body. A mixfix
shape of at least two holes may be a binder too, as the set builder `{_|_}` of set.kurt is. Its
first hole contains the condition, and its last one is the body. A binder cannot also be prefix,
`flat`, `sym`, chained, bound to the calculator, a variable, or already used in a formula. The
declaration `binder` gives a fixed rule of scope, so it makes the symbol a constant. Kurt reports
`const SYMBOL ; added constant` when this role was not already explicit. The symbol may also be
named by its shape, as declared, so `binder sum_(_,_)_` and `binder all__` are `binder sum` and
`binder all`. Another shape is an error that names the declared one. Naming the shape declares
nothing new.

The first example is a quantifier of two arguments, the variable and the body, whose body reaches
over `∧`:

    notation all__ 17
    binder all
    use all x x > 0 ∧ x < 5           ; read as (all x (0 < x)) ∧ (x < 5)

The second example is a binder with an argument outside its scope, as `sum` in analysis.kurt. The
range `(1, n)` stands between the variable and the body, and the body takes `*` but not `+`:

    notation avg_(_,_)_ 65
    binder avg
    use (avg i (1, n) i * 2 + 1) = 0   ; read as ((avg i (1, n) (i * 2)) + 1) = 0

The third example is a mixfix binder, the set builder of set.kurt. The declarations
`notation {_}, {_|_}` and `binder {_|_}` make `{ z ∈ Real | z > 0 }` bind `z` in both of its holes,
as `∀ z ∈ Real ...` does.

#### The body of a binder and its power

The notation of a binder written with a space says how far its body reaches. It gives one power
for the last argument, the hole at its end, as in `notation sum_(_,_)_ 65`, just as
`notation -_ 72` gives the power of its argument. The declaration `binder sum 65` is an error that
says this. A power on a function symbol that is no binder is an error where the symbol is used,
since only the body of a binder is read with it. The body is read with that binding power. The
operators that bind more tightly are inside the body, the others outside. So `sum i (1, n) i * 2`
is `sum i (1, n) (i * 2)`, since `*` has 70. With `+` at 60, `sum i (1, n) i + 1` is
`(sum i (1, n) i) + 1`.

Without a power (`notation sum_(_,_)_`, `binder sum`), the body is one tight argument, as in `f x`.
Then `sum i (1, n) i * 2` is `(sum i (1, n) i) * 2`, and `P x > 0` is `(P x) > 0`. The binders of
minimal.kurt, lambda.kurt, sequences.kurt and continuity.kurt and the `tends` of analysis.kurt are
of this kind. A body that is an application is whole, so `∀ x P x ∧ Q` is `(∀ x (P x)) ∧ Q`. Bodies
in brackets read the same either way, and Kurt prints the body in brackets. The power belongs to the
notation and goes with it through `load`, so two files must declare the same power. It is for a
binder written with a space, not for an infix one.

The theories use these powers. The theory logic.kurt gives `forall`, `exists` and `existsunique`
the power 17. So comparisons, arithmetic and `not` are inside the body, and `and`, `or`, `implies`
and `iff` outside. Then `∀ x x > 0 ∧ x < 5` is `(∀ x (x > 0)) ∧ x < 5`. The theories analysis.kurt
and integral.kurt give `sum`, `max`, `min`, `argmax`, `argmin`, `sup`, `inf`, `lim`, `integral` and
`integrable` the power 65. So `*` and `/` are inside the body, and `+` and `-` outside. Then
`sum i (1, n) i * 2 + 1` is `(sum i (1, n) (i * 2)) + 1`.

#### Several variables

The declaration `nested forall, exists` (logic.kurt) says that the variable of these binders may be
a list. So `∀ x, y P` is `∀ x ∀ y P`, and each name can have its own condition, as in
`∀ x > 0, y > 0 P` (`∀ x > 0 ∀ y > 0 P`). A condition after a list of plain names, as in
`∃ x, y > 0 P`, is a `ParseError`. Only a binder of two arguments, the variable and the body, can be
nested, not `sum` or `lim`.

#### The scope of the bound variable

The scope of the bound variable is the condition and the *last* argument, the body. Arguments in
between are outside of it, as in mathematics. These are the range `(a, b)` in `sum i (a, b) T` and
the point `a` in `lim v a T`. So in `sum x (0, n) (sum x (0, x) x)`, the inner range `(0, x)`
contains the outer `x`.

A schema variable in the body of a binder normally stands for something that does *not* depend on
the bound variable. In `(∀ $x ($x = $T))`, `$T` is one fixed term. A statement variable `%A` may
depend on the bound variable, which is what "forall-elim" is about. A term variable `$T` of an axiom
may depend on it too, in three cases. It may occur as the *whole* body of a binder over the same
variable. Otherwise it may occur only inside binders over that variable, or as the body of a `sub`
for it. The sum axioms of `analysis.kurt` are examples:

    (sum $i ($a, $a) $T) = sub $i $a $T
    $a <= $b + 1 ⇒ (sum $i ($a, $b+1) $T) = (sub $i ($b+1) $T) + (sum $i ($a, $b) $T)

Such a `$T` stands for any summand, which the axioms use only for the bound `$i` or with something
substituted for it. The sum rule of derivatives in `derivative.kurt` is another example:
`(diff $v $a $S) ∧ (diff $v $a $T) ⇒ (deriv $v $a ($S + $T)) = ...`. Only an axiom (`use`, `def`,
`todo`) is read in this way, not the variables of the `∀`s that it writes out. A proven fact holds
for every *term* in place of its variables, since a proof with `let c` is about terms `c`.

The form of the rule alone decides this. There is no way to declare a dependence, such as `$T[$i]`
in Isabelle, or a condition that `$x` doesn't occur in `$T`, as in Metamath. The form shows where a
dependence is meant, and the kernel checks it. No theory has needed more. Anywhere else, `$T` can't
depend on the bound variable, and a rule that would need this can't be written.

#### Conditions

The place of the bound variable may hold a condition on it instead, as in `∀ $n ∈ Nat P($n)`,
`∃ $d > 0 ...` and `lim $x > 0 0 (f $x)`. Without brackets, the condition is a relation whose left
side is the variable. Its right side extends over infix operators (`∀ $x ∈ A ∪ B ...`) and stops at
the first function application, where the body starts. A term `f(x)` written without a space stays
in the condition (`∀ $x ∈ Perp(M) ...`). In brackets, any condition works, as in
`∀ ($x > 0 ∧ $x < 1) (P $x)`.

The binder binds the first symbol of the condition, in the order it is written, that is new or a
variable and not bound by an enclosing binder. Constants, predicates and operators are skipped. So
`∀ x ∈ M ...` binds a new `x`, also a plain name outside of a block. In a rule, `∀ ($a ∈ $G) ...`
binds `$a`, and `∀ ($x < $y) ...` binds `$x`. With a constant `c`, `∀ c < x ...` binds `x`. With a
predicate `P`, `∀ (P $x) ...` binds `$x`. In `∀ (0 < e) (∀ (e < x) ...)`, the inner binder binds `x`,
since `e` is bound outside. Kurt decides this when it reads the line, before anything is reordered,
since a `sym` operator sorts its arguments. It stores the variable with the condition. So the binder
binds the same variable whenever the formula is used later, whatever is a constant then. When a
block closes, its constants are free again. A printed formula reads back in the same way. A
condition without such a symbol is an error ("has no variable to bind").

A condition is part of the formula. The formula `∀ $x > 0 P($x)` is not the same as
`∀ $x ($x > 0 ⇒ P($x))`, and Kurt doesn't treat the condition as an implication. Rules say what a
condition means, as for any other operator. For `∀` and `∃`, `logic.kurt` has these:

    use (∀ (sub $$x $$v %C) %P) ∧ (sub $$x $a %C)  ⇒  sub $$v $a %P                 "forall-cond-elim"
    use (sub $$x $a %C) ∧ (sub $$v $a %P)  ⇒  ∃ (sub $$x $$v %C) %P                 "exists-cond-intro"
    use (∀ (sub $$x $$v %C) %P)  ⇔  ∀ $$w ((sub $$x $$w %C) ⇒ (sub $$v $$w %P))     "forall-cond-def"
    use (∃ (sub $$x $$v %C) %P)  ⇔  ∃ $$w ((sub $$x $$w %C) ∧ (sub $$v $$w %P))     "exists-cond-def"

In a rule (`use`, `def`), a binder with the condition `sub $x $v %C` stands for *any* condition.
Here `$v` is the bound variable, and `%C` is the condition with the hole `$x` for it. Matching
`∀ ($y > 0) ...` gives `%C = $x > 0`, with every occurrence of the bound variable in the hole. So
`%C` never mentions the bound variable itself. The variable `%C` may only be used with something
substituted for `$x`, as in `sub $x ... %C`, and Kurt checks this when the rule is stated. A binder
with a condition never matches one without. So the rules for the two kinds are written separately,
as for `lim` in `analysis.kurt`.

From `∀ $x > 0 P($x)` and `1 > 0` follows `P 1` in one step ("forall-cond-elim"). The fact
`∀ $x ($x > 0 ⇒ P($x))` takes a step of its own ("forall-cond-def"). An example is closing
`∀ $c ($c ∈ A ⇒ $c ∈ B)`, the definition of `A ⊂ B`, after a block `let x ∈ A`, which gives
`∀ x ∈ A (x ∈ B)`.

#### Several quantifiers with conditions

A step is one application of one rule. So a fact with conditions on two quantifiers, such as
`∀ x ∈ V ∀ y ∈ V ((x - y) = (2 * x - (x + y)))`, takes one "forall-cond-elim" per `∀`. Kurt does
this by itself when the line doesn't follow in one step. With `a ∈ V` and `b ∈ V` known, the line
`a - b = 2 * a - (a + b)` is checked with an extra step of its own, the instance for the first `∀`,
shown before it:

       ∀ (y ∈ V) ((a - y) = ((2 * a) - (a + y))) ; 9a by forall-cond-elim(V2, 7)
    9  (a - b) = ((2 * a) - (a + b))             ; by forall-cond-elim(9a, 8)

Kurt handles two or three quantifiers with conditions, and a condition may mention the variable
before it (`∀ x ∈ V ∀ y > x ...`). If a condition is not known, the line fails, and the message names
the condition: "`V2` (line 4) has 2 quantifiers with conditions: it gives this line by 2
"forall-cond-elim" steps, but `b ∈ V` is not known". The same fact without conditions, `∀ x ∀ y ...`,
is opened into variables in one step. Each step has its certificate, and the kernel is the same
(doc/kurt-soundness.md §8.52).

#### Unique existence

The theory `logic.kurt` declares the binder `existsunique`, written `∃! x P(x)`. The symbol `∃!` is
one symbol, typed `\exists!` in the shell. Its meaning is its definition, "existsunique-def":
`∃! x P(x)` holds iff `∃ x (P(x) ∧ ∀ y (P(y) ⇒ y = x))`. With a condition, `∃! x ∈ M P(x)` is
`∃! x (x ∈ M ∧ P(x))` ("existsunique-cond-def"). Three rules follow from the definition and save the
steps through it. The rule "existsunique-intro" concludes `∃! x P(x)` from `P(a)` and
`∀ y (P(y) ⇒ y = a)`. The rule "existsunique-exists" concludes `∃` from `∃!`. The rule
"existsunique-unique" concludes `a = b` from `∃! x P(x)`, `P(a)` and `P(b)`. These rules are axioms,
since a general proof would need `sub` in its lines. The file
proofs/natural-deduction/existsunique.kurt derives each of them from the definition alone, for a
predicate `P`. To use the witness, get `∃ x P(x)` and `pick` from it, or unfold the definition.

#### The description operator

The theory `logic.kurt` also declares the binder `the`. The term `the x P(x)` is the x with P(x), a
term made from a statement. With a condition, it is written `the n ∈ Nat P(n)`. Its one rule, "the",
needs unique existence: `(∃! x P(x)) ⇒ ((a = the x P(x)) ⇔ P(a))`. So from `P(a)` and
`∀ y (P(y) ⇒ y = a)` follows `a = the x P(x)`, and from `∃! x P(x)` follows `P(the x P(x))`. Without
unique existence, nothing follows about `the x P(x)`. The rule without the condition would prove
`false`: nothing has `x ≠ x`, so `the x (x ≠ x) ≠ the x (x ≠ x)` would follow. Kurt has no choice
operator (Hilbert's ε, "some x with P(x)"), because on sets it would bring in the axiom of choice
without notice. The export `kurt --lean` reads `the` as `Classical.epsilon`, and the rule is a
theorem there.

The term has the sort of its variable (`builtin the description`, §8.1). With `real n`,
`the n P(n)` is a number. With `set X`, `the X P(X)` is a set. With a variable without a sort, it is
a term without one. It never has a sort of the symbol `the`. A condition gives no sort, as no fact
does. So `the n ∈ Nat P(n)` is a number only if `n` is. This is sound since every sort has an
object, so the x with P(x) is chosen within the sort of x. The term `size(A)` of finite.kurt is such
a term, "the n with hassize(A, n)" ("size-of"). The files proofs/natural-deduction/the.kurt and
proofs/debug/the-has-the-sort-of-its-variable.kurt show the rules.

### 4.5 `flat` and `sym`

    flat OP     ; e.g. flat "+"
    sym OP      ; e.g. sym "+"

Both declarations require `OP` to be `infix` already. They are two separate laws, and each can be
declared without the other. The declaration `flat` is associativity, and `sym` is commutativity.
The normal form of a term and the search use each of them on its own.

With `flat OP`, a run of `OP` doesn't nest two arguments at a time in the parsed term. So
`a + b + c` parses to one term `(+ a b c)` and not to `(+ (+ a b) c)`. The command `parse a + b + c`
shows the difference before and after `flat` is declared. The terms `(a + b) + c` and
`a + (b + c)` give the same term, and the order of the arguments stays as written. With `sym OP`,
the search may reorder the arguments of `OP` when it looks for a match. So an axiom about `a + b`
also matches a goal written as `b + a`. The printed line keeps your order, so `b + a` is shown as
`b + a`, and `A ∧ B` stays `A ∧ B`, also when it is written `_∧_(A, B)`. The stored formula is the
sorted one. An operator that is both `flat` and `sym`, such as `and` and `or`, gets its arguments
sorted before matching. So Kurt matches its arguments as a multiset. The term `A and B and C`
matches a stored `C and A and B` directly, not only by swapping pairs.

The declaration `flat` alone is the law of an associative operation that isn't commutative, such as
the product of a group or of matrices. Matrix.kurt and field.kurt declare `flat +, times` and
`sym +`. With only `flat ⋆`, Kurt gets `P(a ⋆ (b ⋆ c))` from `P((a ⋆ b) ⋆ c)`, since both are the
term `a ⋆ b ⋆ c`, but not `P(c ⋆ b ⋆ a)` or `P(b ⋆ a ⋆ c)`. With only `sym ⋆`, it gets
`P(c ⋆ (b ⋆ a))`, with each `⋆` swapped, but not `P(a ⋆ (b ⋆ c))`. With both, it gets every order and
grouping. A `flat` operator is a constant (see below). The `⋆` of group.kurt is a variable for the
operation of any group, so its associativity is part of the definition of a group,
`associative($G, _⋆_)`, instead. Each of `flat` and `sym` can be declared only once per operator,
and declaring it again raises an error. If the operator already has a partial `prop` signature
(§5), it must fit a binary operator. Either both argument positions are statement places or
neither is, and there is no information beyond position 2.

Declaring `flat` or `sym` is a claim, of associativity or of commutativity. So it must come before
the operator is used in any formula. It can't be made for an operator that comes with one of Kurt's
theories or with its core, so `sym -` and `sym implies` are errors (see "frozen operators" in
§8.2). It also fixes the operator's meaning, so either declaration makes the operator a constant. A
`flat` operator may also be prefix. Then `f_` and `_f_` are two operators, and flattening `_f_`
keeps a prefix `f` around it, so `f (a f b)` stays as it is. Neither property can be given to a
binder or to a variable operator.

### 4.6 `chain`

    chain OP1 OP2 ...     ; e.g. chain = <=  or  chain iff implies

A chain of relations can be written in three ways. On one line, `a < b < c` is read as
`a < b and b < c`, for every relation between terms (`prop OP 0`), declared in a `chain` or not. A
`chain` line gives the transitivity facts, by the order of its relations, so `a < c` follows from
this line in one step. With number.kurt, this step is "chain-trans->/>" (the name is explained
below). And a chain can go on over indented continuation lines. The declaration `chain` says that
the listed infix operators may be written one after another across indented continuation lines,
as mathematicians write a chain of equations and inequalities. After a chain is declared, the lines

    x = y
      < z

are two separate checked lines, `x = y` and `x < z`. The left side of the second line is the right
side of the previous line. Its relation is the *strongest* one seen so far in the chain, by its
position in the declared list. So with `chain = <`, a chain of `=` and `<` becomes `<` once a `<`
has appeared.

The usual way to write an equation in two lines starts with the left side alone:

    (a + b) * c
      = a * c + b * c

A line that is a term, and no statement, waits for the next line. If that line is indented more and
starts with a relation of a `chain`, the two lines are the statement
`(a + b) * c = a * c + b * c`, checked as one line. Its output is at the line of the relation, and
further lines `  = ...` go on as above. Only the relations of a `chain` continue a term, so `  - x`
after a term is no continuation. Otherwise the term line is an error, "must be a statement", at the
line of the term. This is the case when the next line is not indented, starts with anything else or
with a block keyword, or when the file ends. The shell waits in the same way, so a file can be
pasted into it. Typing a term and then something else shows the error at that next line. Blank
lines and comments between the two lines don't matter.

Declaring a chain also generates transitivity axioms that can be used directly. There is one for
every ordered pair of the chain's operators, with the same rule as above: the operator later in the
list wins. For `chain = <= <`, these include `$a < $b and $b < $c implies $a < $c`, and also every
mixed pair such as `$a <= $b and $b < $c implies $a < $c`. They are named "chain-trans-R/S", after
the two relations. So `<` with `<` is "chain-trans-</<", and `=` with `<` is "chain-trans-=/<". A
pair that two chains share, such as `=` with `=`, is generated once.

With number.kurt, a line prints the names of its second chain, `chain = >= >`. So `a < c` from
`a < b < c` is "by chain-trans->/>", from `a = b` and `b < c` it is "by chain-trans->/=", and from
`a <= b` and `b < c` it is "by chain-trans->/>=". The theory number.kurt reads `a > b` as `b < a`,
so each rule of that chain states the same as one of `chain = <= <`, read from right to left, and
the search finds it first. So given `x = y` and `y < z` as two separately proven facts, not written
as one chain, `x < z` is a single step that cites the generated fact. The reason of the line lists
the facts in the order the search used them, not in the order of the chain. No theory has to write
these rules by hand. A rule combines two facts in one step, like every other rule. Separate facts of
three or more links need explicit steps in between (§6.1).

A *fact* that is a chain of three or more relations is different. From `a = b <= c < d`, one fact
that is the conjunction of its links, the line `a < d` follows. So does any part of it that leads
from the left side to the right side, such as `b < d` and `a <= c`, when the relations combine to
the line's relation. The steps become facts of the line, lettered like the parts of an assumption.
Each link comes by "and-elim", and each combination by a rule "chain-trans-R/S", each with its own
certificate:

       a = b                 ; 8a by and-elim(ch)
       b <= c                ; 8b by and-elim(ch)
       c < d                 ; 8c by and-elim(ch)
       a <= c                ; 8d by chain-trans->=/=(8b, 8a)
    8  a < d                 ; by chain-trans->/>=(8c, 8d)

The file proofs/debug/chain-of-three.kurt has this example. Relations can also be chained on a
single line. The line `a = b <= c < d` means `a = b and b <= c and c < d`, with each middle term
used twice. This holds for any infix operator with a statement as its result and no statements as
arguments (`prop OP 0`), such as `=`, `≠`, `<`, `<=` and `in`, whether or not it is declared in a
`chain`. It does not hold for connectives such as `and`, `iff` and `implies`. The operators of one
chain must have the same binding power. With `notation _<=_ 50 50, _<_ 50 50` and `=` at `20 20`,
`a = b <= c < d` is not a chain but `a = ((c < d) and (b <= c))`. Brackets switch it off, so
`(a = b) = c` is an equation between `a = b` and `c`. The generated transitivity axioms take a
conjunction as premise. So a chain of two relations on one line, such as `a = b <= c`, gives
`a <= c` in one more step (`proofs/arithmetic/chains.kurt`). With three, as in `a = b <= c < d`,
`a <= c` is not derivable in one step. A chain on one line can't be continued on indented lines
below it.

Continuation lines must be indented relative to the line that starts the chain. A continuation at
the same indentation is a `ParseError`, not a chain. All declared chains together must form a
directed graph without cycles, so no order of operators may create a cycle across different `chain`
declarations. Kurt checks this when the chain is declared. Every member must be an infix relation
that is a constant, binds no variable and has a statement as its result. The declaration `chain`
adds the declarations `const` and `prop OP 0` where necessary and reports them. A variable operator
cannot get the generated transitivity rules, since they are fixed.

A chain has at most three operators, so at most 9 rules. With `--strict` (§1), outside the trusted
theories, a `chain` generates nothing. Each of its rules must be a fact before the `chain` line, or
follow in one step, checked as a line is, by the search and then the kernel. The rules are one for
every ordered pair, `($a Ri $b) and ($b Rj $c) implies ($a Rk $c)`, where the later relation
absorbs the earlier one. So `chain = <` is a different claim than `chain < =`. A missing rule is an
error that lists the `show` lines to prove. The notation of the chain, with continuation lines and
`a ≺ b ≺ c`, then uses the proved facts. Without the proofs, `chain R` for an `x R y` that means
`y = x + 1` would give `3 = 2`.

### 4.7 `alias`

    alias NEW OLD     ; e.g. alias "⇒" implies

The declaration `alias` gives an existing symbol a second name. The scanner resolves it before
parsing, without a step of inference. So `implies` and `⇒` are the same everywhere, also inside
axioms already stored in the theory. A `def` (§6.2) is different. It introduces a new constant,
which needs a step of inference to unfold. For `def c = ...` this is "equal-elim", and a
`def P iff ...` is used directly as an implication in both directions. A declaration written with
an alias is about its symbol. After `alias ⊆ subset`, the lines `tex _⊆_ \subseteq` and `chain ⊆`
declare `tex` and `chain` for `subset`. A declaration of the alias itself would never apply, since
the scanner reads every `⊆` as `subset`.

In the theories that come with Kurt (`src/kurt/theories/`), the standard name of every symbol is an
ASCII word, and the Unicode symbol is its alias. Examples are `union` and `∪`, `implies` and `⇒`,
`forall` and `∀`, `<=` and `≤`, `Nat` and `ℕ`. A file may write either, so `A ∪ B` and `A union B`
are the same term. A line is printed as it is written, with the symbols of the line, as
`x ∈ (A ∪ B)` or `x in (A union B)`. The brackets and the order of the arguments of a `sym`
operator are Kurt's, and that order follows the standard names. A line that Kurt derives keeps the
symbols of the facts it comes from, and a theory's rules are written with `∪`. The listings and
messages use the standard name. These are `syntax`, the declarations of `theory`, an error message
(`` `union` ``) and a sort signature (`set _union_ 0 1 2`). The export `kurt --latex` writes a word
as its symbol, so `union` becomes `\cup`, like `∪`. The export `kurt --lean` names a symbol without
a `lean` declaration by its word (`subset`, `divides`, `times_d2`). Other files may declare Unicode
symbols as they like. But the words are symbols of the theories, so a file that loads set.kurt
can't declare a `union` of its own, since one file alone declares a symbol (§8.2).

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

The connectives of modal.kurt are those of its formulas, which are terms, not the core's `implies`,
`and` and so on. Hence the words `imp`, `wedge`, `vee`, `neg` and `bot`. The word `conj` would be
the conjugate of complex.kurt. The symbol `∅` is `emptyset`, since `empty` is the empty context of
lambda.kurt and modal.kurt. A Greek letter has a word too. The inverse `ι` of group.kurt is `iota`,
as the `λ` of lambda.kurt is `lambda`.

### 4.8 Inspecting the grammar

The command `syntax` without an argument prints every declared piece of syntax at every open level.
The command `syntax SYMBOL` prints what is known about one symbol. So `syntax -` prints every shape
of the token (`_-_` and `-_`), and `syntax _-_` prints the infix one. Each shape comes with its
powers, `flat`, `sym`, `chain`, `prop`, sorts, `tex` and `lean`. For a name without a notation,
`syntax c` says that it is an object, applied by the space and curried. The command `theory SYMBOL`
prints every fact in which the symbol appears, like grep. So `theory -` prints those with `_-_` or
`-_`. The command `info` (§4.9) does both at once. The command `help KEYWORD` explains a keyword
with examples, each with a comment on what it does.

The command `parse EXPR` parses `EXPR` without checking it. It prints the expression as an
s-expression, in the normal form that Kurt stores and matches, with `flat` operators flattened and
the arguments of `sym` operators sorted. So `parse c + 1 + c` gives `(+ 1 c c)`. The exceptions are
`=` and `iff`, which are `sym` for the search but keep their written order, so `parse b = a` gives
`(= b a)`. It also prints the same information on each symbol as `syntax`. The command
`tokenize EXPR` shows the tokens before parsing. Each of the keywords `notation`, `infix`,
`prefix`, `postfix`, `brackets`, `arity`, `binder`, `nested`, `flat`, `sym`, `chain`, `sort`,
`prop`, `var`, `const` and `alias`, called without arguments, prints its current table.

### 4.9 Inspecting loaded theories

The command `load` alone shows which files are loaded, with their levels. A declaring keyword alone
lists its table across all open levels. Each line is printed as it would be declared, with its level
and the file and line it comes from. This works for `const`, `notation`, `binder`, `sort`, `prop`
and for a sort name such as `real`, which lists its signatures. The commands `syntax X`, `theory X`
and `info X` ask about one symbol (§4.8):

    load                     ; the loaded files
    const                    ; every constant, with where it was declared
    notation                 ; every notation
    syntax -                 ; how `-` is read: `_-_` and `-_`
    theory -_                ; the facts with the prefix `-`

There is no listing by file. Each entry names the file and line it comes from, so a listing by file
would show nothing new.

## 5. Statements, terms and sorts

Kurt separates statements from terms, and it may separate the terms further by sorts. This section
describes the declaration `prop` of the statement places, the optional sorts with their order and
overloading, why an operator is not an object, and the operator variables that take its place.

### 5.1 Statements and terms: `prop`

Kurt has two categories of expressions. *Statements* are what is proved, assumed and combined with
`∧ ∨ ¬ ⇒ ⇔ ∀ ∃`. *Terms* are the objects. Their sorts are `any` and the sorts below it (§5.2), which
form a directed graph without cycles. So `field ⊂ ring` together with `field ⊂ ordered` is fine.
Where two sorts meet, their meet must be one sort. The declaration `prop` says which places take
statements:

    prop P, Q              ; P and Q are statements (propositional constants)
    prop even 0            ; `even n` is a statement: the result place 0
    prop _∧_ 0 1 2         ; `∧` takes two statements and is one (an operator by its shape)
    prop _=_ 0             ; `a = b` is a statement; its places 1 and 2 are terms

Position `0` is the result, and `1`, `2`, ... are the arguments. The declaration `prop P` is short
for `prop P 0`. The line says what it declared, one line per symbol
(`prop P ; statement places declared`). Every place is a statement place or a term place. A place
that `prop` doesn't name is a term place.

A statement is not an object. A statement at a term place is a type error, as in `c = (A ∧ B)`,
`A ∈ M` or `f(A ∨ B)` for an `f` whose argument is a term. So is a term at a statement place.
Statements are compared with `⇔`, not with `=`. The search and the kernel agree on this, since no
step puts a statement in for a term variable. The Lean export says the same, with statements as
`Prop` and terms as `Obj`. Truth values as objects, such as a function into {true, false} or a
Boolean algebra, are terms of a sort of their own (`sort truth`), never statements. The word `prop`
is no sort. The declarations `sort prop` and `sort any prop` are refused, `sort` doesn't list it,
and no term fits a statement place.

The variable `%A` is a statement variable by its sigil, as `$x` is a term variable. In
propositional logic it is the propositional variable. In a rule of first-order logic it may contain
the rule's term variables, as in `∀ $x %A` with `sub $x $t %A`. A `var p` with `prop p` is the same
with a plain name (§3.2). A statement variable is *schematic*. Free in a `use` or a `show`, it says
"for every statement", as in `use false implies %A` and `show %A ∨ ¬%A`. The search puts any
statement in for it.

Binders range over terms. So `∀ p (p ∨ ¬p)` with a statement `p` and `∀ %A ...` are type errors.
Nothing is lost by this, since the schema says the same, and no file has needed a statement bound
inside a formula (proofs/soundness/binders-range-over-terms.kurt). So `let`, the introduction of
`∀`, fixes a term only. A proof about `%A` needs no `let`. The claim's `%A` is one statement
throughout the proof, and an `assume` holds it fixed (proofs/soundness/let-fixes-a-term.kurt).

A new operator applied to statements gets these places at its first use, and this is final, as the
first sorted use is in §5.2. After `notation _xor_ 20 20`, the term `A xor B` with statements `A`
and `B` makes `xor` take two statements, and `c xor d` with terms is then a type error. A new
constant used as a statement becomes one. Kurt prints the declaration it inferred, such as
`prop P 0 ; added statement places`, next to `const P ; added constant`. Explicit `prop`
declarations help where a stable vocabulary and the early detection of typos matter. With
`--strict`, undeclared symbols are errors too.

Only the lines of `use` and `show` and the bare claims at the top level must be statements as a
whole. The error is "must be a statement". The body of a binder is what the binder says: a
statement for `∀`, `∃` and `{x ∈ A | F}`, and a term for `sum`.

### 5.2 Optional user sorts

Sorts are optional. A theory that declares none has only the two categories of §5.1, statements
and terms, with all terms of the sort `any`. A theory declares the further categories it needs:

    sort nat, vec
    nat a, b
    vec v, w

Each new sort name becomes a declaring keyword with the same notation of positions as `prop`:

    nat _+_ 0 1 2          ; result and both arguments are natural numbers
    prop _<_ 0             ; the result is a statement
    nat _<_ 1 2            ; both arguments are natural numbers
    vec · 0 2              ; vector result and second argument
    nat · 1                ; natural-number first argument

The theories follow a convention, which is not a rule of the language: sorts are written in lower
case, sets with a capital letter. The declaration `real x` says what kind of thing `x` is, which
is syntax. The fact `x ∈ Real` says something about `x`, since `Real` is a set, an object that a
fact can be about. The sort of numbers is `real` (set.kurt, `real ⊂ set`). Kurt computes exactly
with the rationals among them. The sets of numbers are `Nat`, `Int`, `Rat` and `Real` (`ℕ`, `ℤ`,
`ℚ`, `ℝ`).

All sorts are inhabited, since a model has at least one object of each (doc/kurt-spec.md §2.2). A
file that declares a sort and names no object of it gets a warning at its end ("the sort `vec` ...
has no constant in this file"), since it assumes such an object. An object of the sort is a
constant of the sort or of a smaller one, or a numeral. A sort that a theory of Kurt declares, such
as `real` of set.kurt or `typing` of lambda.kurt, gets no warning, since the file doesn't declare
it.

Position `0` is the result, and positions `1`, `2`, ... are the arguments. A symbol without
positions is short for the position 0, so `nat a` means `nat a 0`. For a symbol that is not an
operator, `nat a` declares an *object* of sort `nat`. An object stays one. After `set f`, the
declaration `arity f 1` (or `prefix`, `infix`, `postfix`) is an error. After `arity f 1`, the sort
of `f`'s values is written with its place, `set f 0`, and `set f` alone is an error. A function
symbol whose values are sets is `arity f 1` followed by `set f 0`. Then `f` itself is not an
object, and `f = g` is a type error. A mapping of set.kurt is different: `set f` with
`f : A → B`.

The value `f(a)` of such an object has no sort, whatever the sort of `f` and wherever the value
stands. The value is fixed by `f` and `a`, so neither `set f` nor a sorted place may claim a sort
for it, and Kurt infers no sort for `f` from the place of its values. The term `f(1) + 1` is a
type error that says so. A number equal to `f(1)` comes from the rule "real-number" of number.kurt
(`$x ∈ Real ⇒ ∃ $k ($k = $x)`, with `$k` a number). So `f(1) ∈ Real` by "apply-in", and then
`pick y with y = f(1)` for a `real y` (proofs/debug/value-of-a-mapping-has-no-sort.kurt). Where the
values of `f` all have one sort, the file says so before it says anything about `f`, with
`set f(_)` after `const f` or `var f`. Then `f(S) ⊂ f(T)` is a statement
(proofs/classics/knaster-tarski.kurt). This declaration is a claim about `f`, like its sort, since
it assumes that such an object exists. So `--strict` refuses it, as it refuses `flat`. In the ZF
model of the Lean export, every object is a set. A fact about a variable `h` with `set h(_)` is used
only for an `h` whose values are sets too, and a bound variable has no such sort
(proofs/soundness/sort-of-the-values-of-a-mapping.kurt).

A symbol defined by a `def` (`def coset($a) = {...}`) has the sort of its definition without a
declaration. Positions that no declaration mentions stay unconstrained. Different sorts may describe
different positions of one operator, but one position cannot have two sorts. A sorted variable stays
constrained when Kurt instantiates it as part of a rule, also after the rule crosses a `load`. The
search and the kernel both check the constraint.

#### Subsorts

An item of a `sort` line is one name, or a chain of names read like `chain` (§4.6). The line
`sort set real int` declares the names that are new and makes `int ⊂ real ⊂ set`. Commas separate
items, so `sort set real, set vec` gives `set` two subsorts. The relation is a directed graph
without cycles, closed under transitivity, so `int ⊂ set` holds too. A cycle is an error, also one
that a `load` would make. The line says what it declared:

    sort set real int                          ; real ⊂ set, int ⊂ real

A value of a sort fits a position or a variable of the same sort or of a bigger one. So a number
fits where a set is required (`3 ∈ {3}`), and a set doesn't fit where a number is required
(`{1, 2} + 0` is a type error). A sorted rule stays strict. A rule about the numbers never applies
to a set, and a rule about the sets applies to a number. A sort name in the place where a symbol is
declared is refused with a hint, so `set real` says "a subsort is declared with `sort set real`".
The command `sort` alone lists the sorts and the subsorts, with where they were declared.

The sort `any` is the sort of all objects, and every sort is below it. Every symbol without a sort
is over all objects. This holds for a variable, a bound variable and a constant of a block, inside
a formula as at its top. So `∀ x (x ∈ A ⇔ x ∈ B)` is about all objects wherever it is written, and
it matches "extensionality". A constant is over all objects until a use gives it a sort. The sorts
`set` and `real` (set.kurt) are restrictions below `any`, with `real ⊂ set`. So a binder over the
sets ranges over fewer objects, like a binder over the numbers. The theory set.kurt declares the
places that are sets (`set _∈_ 2`, `set _⊂_ 1 2`, `set _∪_ 0 1 2`, ...) and has no `default`. So an
element is any object. Elements are the left side of `∈`, an element of `{a, b}`, the variable of a
set builder and a component of a pair.

A fact gives no sort. The fact `x ∈ Nat` says nothing about the sort of `x`, since sorts are syntax
and facts are semantics. The binder `∀ x ∈ Nat` ranges over the numbers only where `x` is a number
by its places (`x + 1`) or by `default real`. The induction of natural.kurt applies to it only then,
so a proof about numbers writes `default real`. There, `∀ n (n ∈ A ⇔ n ∈ B)` is about the numbers
only and doesn't match "extensionality". For sets of numbers, number.kurt has "ext-real":
`(∀ n (n ∈ A ⇔ n ∈ B)) ∧ A ⊂ Real ∧ B ⊂ Real ⇒ A = B`. It uses the set `Real` of all numbers
("real-all": every number is in it), with `Int ⊂ Real` and `Rat ⊂ Real`, and natural.kurt adds
`Nat ⊂ Real`. These are rules with proofs in Lean, not a link between sorts and sets
(proofs/natural-numbers/sets-of-numbers-are-equal.kurt). The symbols `ℕ`, `ℤ`, `ℚ` and `ℝ` (typed
`\N`, `\Z`, `\Q`, `\R`) are aliases of `Nat`, `Int`, `Rat` and `Real`. The elements of a set written
by its elements (`{1, 2}`, `{0, 2, ...}`) have the sort of the elements. A polymorphic rule writes
its bound variable as `$$x`, as logic.kurt does in `∀ $$x %A ⇒ sub $$x $a %A`. Such a rule is used
for a binder over any sort, and the checker verifies that `$$x` occurs only in its binder, in `sub`s
and as a side of `=`.

#### Inference and `default`

A symbol without a declared sort takes the sort of its first sorted use, in every file. With
`real _+_ 0 1 2`, the lines `const x` and `x + 0 = x` make `x` a number, and `x ∈ A` makes `A` a set.
The line that gives a symbol its sort says so, like an inferred `prop` signature. The message stands
before the line, where the declaration would be written in the file:

       real x                         ; sort inferred
    7  x + 0 = x                     ; by add-identity

The command `info x` shows the sort and how it came (`real x 0 ; level 1, f.kurt:7 (inferred)`), and
so does the hover of the line in an editor. The relation `=` is polymorphic and gives no sort.

Where a use also takes smaller sorts, the `default` of the file decides, if it fits. The left side
of `∈`, for example, takes any object, and a number fits there. Without a default, the position's
own sort decides, so `x ⊂ A` makes `x` a set. The default decides only at an element (the left side
of `∈`, an element of `{a, b}`), not at a set. In `$a ∈ $A`, `$A` stays a set. Before its first
sorted use, a symbol has no sort and is any object. The equation `x = y` is no sorted use, since `=`
gives no sort.

The first sorted use is final. No later line changes the sort of a symbol. After `x ⊂ A` makes `x` a
set, a later `x + 1` is a type error, although a number is a set. To use `x` as a number, declare it
before its first use (`real x`), since a number fits wherever a set is required. The message names
both places and says what to declare:

    TypeError: `x` has the sort `set` (inferred at line 3), but here it is used as `real` -- the first
    sorted use decides; to make it a `real`, declare `real x` before that use

A fact gives no sort, so `b ∈ Nat` doesn't make `b` a number. The message says this too, when such a
fact is known. Other sorts are final as well: a declared sort, the sort of a defined symbol
(`def c = R` gives the sort of `R`), the sort of a witness (`pick w with ...` gives the sort of the
variable of the existential) and the sort of a symbol of a loaded file.

The declaration `default SORT` needs a preceding `sort SORT` and cannot name `prop`. It stands at
the top level of a file, not inside a block. From this line on, every `$` variable, operator
position, bound variable and new constant of this file without a declared or inferred sort gets
SORT. The positions of an operator get it at the operator's first use after the line, except for a
statement place. The variable of a binder gets it with the binder, so in `sum i (0, n) i` the `i` is
a number. A file says `default` once, at the top level, and a second one is an error. Inside a
`sandbox` or `expect`, whose content is discarded, it may appear once more. Otherwise a reader would
have to find the last `default` above a line to know the sort of a new name in it. For the same
reason, `calc on` is said once too (§10). The `default` doesn't cross `load`, but the sorts that it
gave to the file's symbols do, as sorts do.

The command `default` alone names the default in force, or says `; no default sort`. The line
`default any` is the same as none, since a symbol without a sort is any object anyway, and a
constant gets its sort at its first sorted use. The theories number.kurt, natural.kurt,
divisibility.kurt, interval.kurt and the analysis theories have `default real`. The theories
set.kurt, group.kurt, field.kurt and vectorspace.kurt have none, since their symbols are over all
objects. A proof file has none unless it wants one. After `default real`, every symbol that has no
other sort is a number. What the line itself says counts as another sort. In
`use A = {n ∈ Nat | n > 2}`, the other side of `=` is a set, so a new `A` is a set there, not a
number (`proofs/soundness/default-yields-to-equality.kurt`).

Without a `default`, the variable place of a binder of the file gets the sort of its variable at the
binder's first use. It comes from the variable's places in the binder. Where the body is a schema,
it comes from what the `sub`s of the line put in for the variable. After `binder lam`, the rule
`use ap (lam $x M) N = sub $x N M` with a `tm` `N` says `tm lam 0 1 ; sort inferred`. So the rule is
about `lam` over the `tm`s, like the `lam x (ap x x)` that it is used for, whose `x` is a `tm` by its
places. Without that place, the rule's `$x` has no sort, and its binder is over all objects. A binder
over all objects is not a binder over `tm` (§5.2), and only a `$$x` stands for a binder of a smaller
sort (`proofs/logic-encodings/hol-lambda-schema.kurt`).

Variables, that is `$x`, a `var` and a bound variable, get their sorts per formula, from all their
places in it. So the same formula always reads the same. A constant of a block keeps the sort it got
there when the block closes. After `let x` and `x + 1 > x`, the block gives a `∀ x (...)` over the
numbers, also if the last line doesn't mention arithmetic. The kernel checks this
(doc/kurt-kernel.md).

#### A checker sort versus an object-level carrier

The declarations `sort nat` and `const Nat` express different things. A sort belongs to Kurt's
checker:

    sort nat
    nat n

This constrains where `n` may occur, but `nat` is not a term, a set or a statement. The theory
`natural.kurt` declares `Nat` as a constant of the logic, of sort `set`. With the membership of
`set.kurt`, `$n ∈ Nat` is an ordinary mathematical statement that can occur in assumptions and
theorems. The two don't meet. The fact `n ∈ Nat` gives `n` no sort, and the declaration `real n`
does not prove `n ∈ Nat`.

A sort does not decide whether a symbol is a constant or a variable, just as `prop`, `infix` and
`arity` do not. Write `var a` or `const a` when the role matters. Otherwise the usual rule of the
first use applies. A declared sort name is reserved and cannot also be a term symbol or a Kurt
keyword. Declarations of sorts and signatures must precede the symbol's first use.

For a binding operator, the declared sort of its first position also gives the sort of a fresh bound
name in the body. The term `sub x a A` keeps the result sort of `A`. If `x` has a sort, its
replacement `a` must have it. A rule of logic.kurt, written with `$$x`, is used for a binder of any
sort, such as `∀ x` over the numbers. Its bound variable stands for the binder's, and each `sub`
checks the sort of what it puts in. All `$$` binders of one use are over the same sort. Only a rule
whose `$$` variable occurs nowhere but in `sub`s, in `=` and where it is bound is used in this way.
The rule "extensionality" has `$c` in its body, so it is about all elements. For the numbers alone
it would prove `∅ = {∅}` (doc/kurt-soundness.md §8.41-§8.42).

#### Order-sorted logic, and why it is sound

With these sorts, Kurt is an order-sorted logic. The sorts are partially ordered with `any` on top,
a value fits wherever a bigger sort is required, and a rule can be stated for every sort at once
(`$$x`). Several conditions make this sound. Every variable has a sort, and substitution respects
it. Binders are the same only over the same sort. A polymorphic rule has one sort per use, and
`$$x` stands only where the sort doesn't matter. Sorts are not empty, and every two uses of a
symbol have a meet. The search enforces each condition, and the kernel enforces it again. The tests
in `proofs/soundness/` and the Lean export check them. Section 10 of doc/kurt-soundness.md says
where each is enforced and tested. Restriction, from a `∀ x P` over `set` to one over `real`, and
widening, from an `∃ x P` over `real` to one over `set`, are not rules. They are done by `let` with
"forall-elim" and by `pick` with "exists-intro" (proofs/restriction-and-widening.kurt).

Every `sort` declaration at the top level crosses `load` as part of the theory's vocabulary, even if
no exported fact uses it yet. The subsorts cross too. Sort signatures cross with the symbols that
exported facts need, but not those of `$` variables, whose sorts are in the facts. All declarations
keep their source locations. One file alone declares a sort. The theory set.kurt declares `set` and
`real`, and number.kurt loads set.kurt. These commands show them:

    sort                     ; `any` plus every user sort, and the subsorts
    nat                      ; every nat signature
    term                     ; the signatures of the sort `term` (lambda.kurt)

Equality stays polymorphic. The declaration `prop _=_ 0` constrains its result but leaves its two
operands without sorts. A theory may add more specific operators when it wants stronger checks.

#### Overloading

An operator may have a second signature on the same places, for a sort that fits the first one
(`real ⊂ complex`). The operators `+ - * / ^` of number.kurt have one on `real` and, after
`load complex`, one on `complex` (complex.kurt). A signature has one sort at all its places. In
`complex _^_ 0 1 2`, the exponent of `z ^ 2` is a complex number too. So `abs : complex -> real`
can't be such a signature, and complex.kurt has `cabs` instead. A term gets its *least sort* from
its syntax. So `1 + 2` and `x + y` for reals are `real`, and `z + 1` with a complex `z` is
`complex`. Then `(1 + 2) < 3` is well-sorted, and `z < 3` is a type error, since `<` is on `real`.
A law of the reals is not used for a complex value, since `z + 1` doesn't fit its `real` variable.
The theory complex.kurt has the same laws for `complex`. A new constant at a place of an
overloaded operator gets the smallest sort, so `x + 1` makes `x` a `real`. A complex constant is
declared (`complex z`). Only a theory of Kurt can add a signature to an operator of another file. A
signature for unrelated sorts, such as `real` and `vec`, is not possible. Section 8.5 of
doc/kurt-kernel.md has the soundness argument.

#### Widening a place

A second signature at some argument places, not at the result, with a sort above the one they have,
widens these places. The theory sequences.kurt has `real converges 1 2 3` and then
`ereal converges 2`. So the limit of `converges n L T` may be ∞ or -∞, of the sort `ereal`, with
`real ⊂ ereal`. The result is one signature, with the larger sort at those places. A value of
`ereal` fits there. A rule with a `$L` that also stands at a `real` place, as in `abs(... - $L)`, is
about numbers only. A new constant there gets the smaller sort. After `let L` and
`converges n L n`, `L` is a number, as before the widening. The same holds for a `$` variable that
has no other place. So `(converges $n $L $T) ⇒ (lim $n ∈ Nat ∞ $T) = $L` is about a real `$L`. A
variable for every value is declared, as `ereal $u`. The result is unchanged, so every term keeps
its sort (proofs/debug/widening-a-place.kurt, proofs/soundness/infinity-is-no-number.kurt).

#### A table of sorts per operator

The places in a sort line are the argument positions of the symbol, `0` for the result and
`1, 2, ...` for the arguments. An operator is named by its shape, and the token `-` is two operators,
each with its own table. The line `complex _-_ 0 1 2, -_ 0 1` of complex.kurt gives the infix
`a - b` (places 0, 1 and 2) and the prefix `- x` (places 0 and 1) their overloading along a chain
of sorts (doc/kurt-spec.md §2.3a). A sort line for a symbol of a theory of Kurt is refused ("it would
change the meaning of `-`"), and so are `brackets` and `chain` for it.

### 5.3 Operators are not objects; functions as values are mappings

An operator is not an object. This holds for a function symbol (`arity f 1`), for `+` and `∪`, and
for a predicate. An operator is applied. It is never compared, quantified over or passed where a
term is required. So `f = g` for two function symbols, `P(f)` and a `∀ x` instantiated with `f` are
type errors ("`f` is an operator without its arguments -- an operator is not an object; a function as
a value is a mapping"). The one exception is an *operator parameter*, a place where a defined
predicate takes an operator. The theory group.kurt defines `group($G, _⋆_, $e, ι_)` with the
operator variables `⋆` and `ι`. So `group(R, _+_, 0, -_)` passes `+` and `-` there. This is a
schema, which the definition unfolds into first-order formulas about `+` and `-`.

A function that is a value is a *mapping* of set.kurt. It is a set of pairs, written `f : A → B`
and applied by `f(a)`, and `f a` is the same term. Mappings are objects. They are compared, since
two mappings from `A` that agree on `A` are equal ("function-extensionality"). They are elements of
sets, and a quantifier ranges over them. The fact `f : A → B` is the mixfix `_:_→_` (§4.3), read as
`f ∈ map A B`. Here `map A B` is the set of all mappings from `A` to `B`, written `B^A` in LaTeX. The
signs `:` and `→` are no symbols of their own, so `x : A` and `A → B` alone are errors. Like every
fact, `f : A → B` gives `f` no sort, so the file declares `set f`
(proofs/set-theory/function-extensionality.kurt):

    set f, g
    use f : A → B
    use g : A → B
    use ∀ a ∈ A (f(a) = g(a))
    f : A → B ∧ g : A → B ∧ ∀ a ∈ A (f(a) = g(a))
    f = g                                 ; by "function-extensionality"

If an operator were also a value, `f = g` would rewrite `f c` to `g c`, `P(f)` would be a formula,
and `∀ k` would include the operators. This has no first-order meaning. The soundness argument
(doc/kurt-kernel.md §8) models an operator as a total function, not as an object. In the model of
the Lean export, the sets of ZF, the operator `∪` or the `+` of a field as an object would be the
graph of an operation on all sets, which is a proper class. A bare operator would also have the
sort of its result. With `real f 0 1`, the function `f` would count as a number, so `f + 0 = f`
would be well-sorted and a fact about all numbers would apply to `f`. Operators as objects would
need an applicative semantics, a sort of their own for operator values and a Lean model with
objects that are not sets, which is higher-order logic. Kurt stays first-order. Operators are
applied, mappings are the functions one can talk about, and the operator parameters of structures
are schemas. The search, the kernel and the type check agree on this.

### 5.4 Operator variables: `var ⋆` with `notation _⋆_ 70 70`

An operator is not an object (§5.3). So a definition or theorem that holds for *every* operation,
such as a group, a field, "associative" or "reflexive", can't take the operation as an argument.
Kurt uses an *operator variable* instead, a symbol that stands for an operator. It is declared in
two lines, its shape and `var`, both before its first use:

    notation _⋆_ 70 70      ; its shape: an infix operator of two arguments, as `+` is
    var ⋆                   ; ... and a variable: it stands for any operator of that shape

    notation ι_             ; a function symbol of one argument (§4.3; `arity ι 1` for short)
    var ι                   ; ... as a variable: it stands for any operator of one argument

    notation _R_ 20 20      ; a relation: an infix operator ...
    prop _R_ 0              ; ... whose value is a statement (place 0, §5.1)
    var R

Any shape can be a variable: an infix, prefix, postfix or mixfix operator (`notation`) or a function
symbol (`notation f_`, or `arity`). Without a `prop`, its arguments and its value are terms. A
relation written as a function, with `prop R 0` and `var R`, is applied as `R(x, y)`. A `var` of a
symbol that is already a constant or already used in a formula is an error
(``symbol `c` is already used as a constant``, ``symbol `_⋆_` has been already used in a formula``).
The theory group.kurt writes `notation _star_ 70 70`, `alias ⋆ star` and `var star` for its
operation, and `notation iota_`, `alias ι iota` and `var iota` for the inverse. The word is the
standard name and the symbol its alias, declared before the `var`. An alias of a symbol that is
already a variable is an error that says to write the alias first
(``write the `alias ⋆ star` before the `var` ``). These are the rules:

1. *In a rule, an operator variable matches an operator by itself.* The pattern `$a ⋆ $b` matches
   `x + y`, `x mix y` and `a ⋆ b` through the unifier (`⋆ := +`), not as a hole at a term (§8.1).
   The pattern `ι $a` matches `- x` and `inv x`. The properties of the operator it stands for
   (`flat`, `sym`) apply as usual.
2. *An operator parameter is a place where a defined predicate takes an operator.* In the definition
   it is written with its holes (§4.3), as in `def selfinverse($A, _⋆_, $e) ⇔ ...`. So it is at a
   use too, as in `selfinverse(R, _mix_, e)` and `group(R, _+_, 0, -_)`. The spellings `(mix)` and
   `(+)` are errors. This is the only place where a bare operator is allowed.
3. *A definition with an operator parameter is a schema.* The line `use selfinverse(R, _mix_, e)`
   unfolds into the first-order formula `e ∈ R ∧ ∀ a ∈ R (a mix a = e)` about the actual `mix`. No
   operator is ever a value, so the soundness argument stays first-order.
4. *The operator passed must fit the parameter.* The declarations of the operator variable fix the
   signature of the parameter, which is its number of arguments and its statement places (`prop`).
   The operator passed must have the same number of arguments and the same statement places,
   whatever its shape: prefix, postfix, infix, mixfix or a function symbol. So `ι` takes `-_`, `_!`
   and `inv_`, as in `group(R, _+_, 0, inv_)`. An instance is a tree, nothing in it is parsed again,
   and each node prints in the shape of its own symbol. The bare name `inv` is an error that says to
   write `inv_`. A side without a declared shape is not compared. Neither are the statement places of
   a new operator passed, one that is unused and has no `prop`, since its first use decides them
   (§5.1). A mismatch is a type error at the argument (with group.kurt and number.kurt,
   `proofs/errors/operator-argument-fits-parameter.kurt`):

       use closed(G, _and_)     ; TypeError: `_and_` takes statements, but the parameter `_⋆_` of `closed` takes terms
       use closed(G, _<_)       ; TypeError: `_<_` is a relation (its value is a statement), but the parameter
                                ; `_⋆_` of `closed` is an operation (its value is a term)
       use closed(G, -_)        ; TypeError: `-_` is a prefix operator of one argument, but the parameter
                                ; `_⋆_` of `closed` is an infix operator of two arguments

   The binding powers are not compared, and neither are the sorts. The definition is parsed once,
   with the powers of the parameter, and its instance is a tree in which nothing is parsed again. So
   `a ⋆ (b ⋆ c)` with `⋆ := +` is `a + (b + c)`, whatever the powers of `+`. A line written by hand,
   such as the unfolding in the example below, is read with the powers of the actual operator.
5. *Everything else with an operator is refused.* An infix operator without brackets at an argument
   is a parse error (``token `+` cannot start an expression``). The equation `_mix_ = _mix_` is a
   type error, since an operator is no object, and so is quantifying over it (`∀ ⋆ (x ⋆ x = x)`).
6. *The `var` stays in its file.* Only the `notation _⋆_` is exported by `load`, not the `var`. So a
   file that loads `group.kurt` can use `⋆` as an operation of its own (tutorial 24).
7. *It replaces namespaces* (§11.2). Which `+` is meant is something you pass in, not something you
   look up.

The example `proofs/debug/operator-variable.kurt` defines a predicate with an operator parameter
and uses it for an operation of its own:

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

A relation is a parameter in the same way. With `notation _R_ 20 20`, `prop _R_ 0` and `var R`, a
file can write `def reflexive(_R_, $A) ⇔ ∀ $x ∈ $A ($x R $x)` and then `reflexive(_<=_, A)`. The
line `reflexive(_+_, A)` is a type error, since `_+_` is an operation.

## 6. The theory: making and using claims

The *theory* is the list of facts in scope: the axioms, the definitions and the facts proved so far.
Kurt checks a file in one pass. Each statement at the top level is read, parsed, checked for its
types and evaluated in order. If it succeeds, it is added to the theory. If it fails, Kurt reports
an error, and in a file the check stops there.

### 6.1 Bare claims

A line that is just an expression, without a keyword in front, is a *claim*. Kurt tries to derive
it from the current theory and, if it succeeds, adds it to the theory. A conjunction may be derived
conjunct by conjunct and then combined by "and-intro". A few rules are built into Kurt (§8.1):
"and-intro", "impl-elim" (modus ponens) against every fact in scope, and "top-intro" for the
symbol `true`. Kurt also uses an `iff` fact as an implication in both directions, computes
"by calc", closes `case` blocks "by case-elim" and makes the rules "chain-trans-R/S" of a
`chain`. A derivation is a *single* step. Given `A`, `A implies B` and `B implies C` in the theory,
Kurt does not derive `C` in one step. The proof first derives `B` as a line of its own.

When a claim fails, Kurt says that it found no derivation in one step. It shows at most three rules
whose conclusions match the goal, with their missing premises. These come from a bounded search.
They are no certificates, and they don't say that the claim is false. The same information is in
`CheckResult.failure`, in the failing JSON event and in the field `data.failure` of the diagnostic
of the language server.

Where the claim and every fact of the context are propositional, Kurt also looks for a
*counterexample* by truth table. This is an assignment of the atoms that makes every fact true and
the claim false. If there is one, the explanation ends with a line like this one, for the claim `B`
from `A ⇒ B` and `A ∨ C`:

    a counterexample: with `A` false, `B` false and `C` true, every fact holds but the claim doesn't -- it does not follow from these facts

The field `failure.counterexample.assignment` has the assignment, `{"A": false, "B": false, "C": true}`.
Unlike the missing premises, a counterexample is a statement about the claim itself. No proof of any
length derives the claim from these facts. The connectives with a truth table are `∧`, `∨`, `¬`,
`⇒`, `⇔`, `true` and `false`. Any other statement, such as `A`, `P a` or `x ∈ B`, is an atom whose
truth is free. Some facts can't be evaluated: a fact with a quantifier or an object variable (`$x`)
and a fact with a statement under an operator the table doesn't know (`A ⇐ B`). Every rule of
logic.kurt, of equality.kurt and of the theories on them is such a fact. Where one is in the
context, nothing is said, whatever the atoms. So counterexamples come in propositional contexts:
the core, propositional.kurt and `prop A, B`. The rules of propositional.kurt are schemas over
statements (`%A ∧ %B ⇒ %A`) and hold in every row. The table has at most 12 atoms and gets a
fraction of a second. Beyond that, nothing is said either. When no counterexample is reported,
nothing follows from that, and the claim may hold in more steps than one. Before it is reported, the
assignment is checked again, by an evaluator separate from the one that searched for it. The search
runs only after a line has failed, so it never changes what Kurt accepts.

#### Running time

Since a claim is one step, its search is bounded. Kurt tries the facts, then the rules whose
conclusion can match the claim, and for each rule the facts for its premises. The rules are found by
an index on the top-level operator of their conclusion. So what makes a line slow is not the length
of a proof. It is the number of rules that could have concluded the claim, times the size of the
theory in which their premises are searched. A theory with many rules for the same conclusion makes
every line that reaches them slower, and so does a rule whose conclusion is only a schema, like
"equal-elim". The lessons and most proofs of this repository check in a second or two, and the
larger theories (natural.kurt, field.kurt) in several seconds. The script `scripts/bench.py`
measures a set of representative files, before and after a change to the search. A `.kurtc` file
(§1) makes a second check of a file much faster, since each step first tries its stored certificate.

#### Rewriting

Rewriting has an exception to the single step. A rewriting step is a chain `X = A` / `= B`, or a
claim that changes one place of a recent fact. It may use a rule with conditions, such as
`$a ∈ K ⇒ 1 · $a = $a`, if the conditions are facts. Kurt then derives the instance `1 · b = b`,
with the fact `b ∈ K` of line 12, as a step of its own (`17a`, not printed) and rewrites with it.
The reason names the rule with the lines of its conditions, `by equal-elim(K7(12), 16)`. Both steps
have their certificates, which the kernel checks, and `cert 17` and the hover of the editors show
both. With `calc on`, an equation without conditions is used in the same way where the line has the
instance computed. With `A(0, $n) = $n + 1` "A-zero", the line rewrites `A(0, A(0, 1))` to `A(0, 2)`
with the instance `A(0, 1) = 2`, `by equal-elim(A-zero, 16)`. A condition that the calculator gives,
such as `1 > 0`, isn't named.

The first line of a chain, `L = R`, is rewritten like the later ones, as if `L = L` (equal-intro)
were the line before it. So `a ⋆ e = a ⋆ (inv(a) ⋆ a)` follows by "left-inverse" inside the term. A
line that changes up to four places at once, such as `x + y = 0 + 0` from `x = 0` and `y = 0`, is
checked place by place. Kurt adds the lines in between as steps of their own (`17a`, `17b`, ...),
each one rewrite with its certificate. Both are tried only when nothing else gives the line.

A rewrite may also change a *part* of the arguments of a `flat` operator, where flattening removed
the node. In `x·x + x + (- x) + (- 1)`, the rule `$c + (- $c) = 0` rewrites `x + (- x)`. For a `sym`
operator this may be any part. Otherwise it is only arguments next to each other, as in
`b · l · a` to `b · a · l`. The place is found by comparing the line with the one before. The kernel
flattens after substituting, as always.

#### The reason of a line

A claim that is the same as the last fact of the theory is logged as a restatement of it (`by 2`)
and not added again. Each checked line is logged with the short form of its certificate (§6.5),
which is the rule applied to the facts it was used with. So `by 13(14)` is the unlabelled
implication of line 13 applied to the fact of line 14, and `by equal-elim(11, 10)` is the rule
"equal-elim" applied to lines 11 and 10. Further, `by 3` is an instance of the fact of line 3, and
`by and-intro(12a, 12b)` a conjunction checked conjunct by conjunct. The result of a block that
closes is numbered by the lines of the block, from the line that opened it to its last one. In
`; 15-23 by impl-intro`, the `assume` is at line 15 and the block goes to line 23. With `false` at
its end, the reason is `; 15-23 by not-intro`. A step that uses the block names its lines, as in
`by case-elim(14, 15-23, 24-30)`. A cited line that is only admitted (`todo`, §6.3) says so, as in
`by and-intro(5, 6 (todo))`.

Kurt prints the number of a line of the file in front of it, and the reason goes without it. A
derived line has no number in front, and its number is in the reason (`; 12a by and-elim(12)`,
`; 15-23 by impl-intro`). With `kurt --no-line-numbers`, every number is printed in the reason
instead (`; 4 by 2(3)`). If the line has a comment of its own, the comment stays on the line, and
the reason goes on the next line:

       4  B                                         ; modus ponens
                                                    ; by 2(3)

A comment that ends with the reason of the line, as `kurt --annotate` writes it (§1), shows the
reason once. With `kurt --all-lines`, an empty line and a line with only a comment are printed too,
as written and with their numbers, so that the output reads like the file. By default they are not
printed:

       1  ; modus ponens
       2
       3  use A implies B                           ; without proof

A file that is loaded prints nothing. The events of `--json` and of the editors are only the lines
that are checked.

#### Labels on claims

A label (§6.2) works on every statement, with a keyword or without one, since all of them are
read by the same rule. A bare claim can have a label and be marked `local`, as an axiom can:

    use P implies Q
    use P
    Q  "derived-q"        ; a label on a bare, derived claim works too

The label decides whether `Q` is exported when this file is loaded elsewhere (§8.2). Whether the
fact came from `use` or was derived as a bare claim doesn't matter.

### 6.2 How to define things: `def` and `use`

    use EXPR              ; use EXPR "label"
    use EXPR local "label"     ; also use EXPR "label" local
    def SYMBOL = EXPR
    def SYMBOL iff EXPR

There are two ways to write what mathematicians call a definition, depending on the kind of
definition:

- *`def`* is for a conservative extension by a definition. One new name is introduced as an
  abbreviation for a term or property that the language can already express.
- *`use`* is for any broader principle of definition, such as a recursive, conditional, implicit or
  characterizing definition. Such a statement is an *axiom* to Kurt, also when its label ends in
  `-def`.

These examples only add names for expressions that the language already has:

    def four = 2 + 2
    def square($x) = $x * $x
    def even($n) iff exists $k ($k in Nat and $n = 2 * $k)

Every accepted `def` can be eliminated. Expand the new symbol by its definition, and the theory says
nothing new in its old vocabulary. So `def` extends the language without making the theory stronger.
Kurt checks the conditions on the form that are described below. That this check is sound is part
of what Kurt trusts about definitions.

A recursive definition is not such an abbreviation. Kurt has no check of termination, constructors
or coverage that would justify one as conservative. So its equations are written as axioms:

    const fact
    use fact(0) = 1                                      "factorial-zero"
    use $n in Nat implies fact($n + 1) = ($n + 1) * fact($n)  "factorial-step"

The same holds for a characterization of an existing object or notation, and for a defining
equation with conditions. The keyword `use` says what such a line is. Kurt accepts the formula
without proving existence, uniqueness, termination, consistency or conservativity. Such axioms can
make a theory stronger, and if they are wrong, they can make it inconsistent. So the conditions on
the domain that they need belong in the formula. Kurt checks steps, not axioms. The line `use 2 = 3`
is accepted also with `calc on`. The calculator then gives `¬(2 = 3)`, and `false` follows by
"bottom-intro":

    load number
    calc on
    use 2 = 3            ; without proof
    ¬(2 = 3)             ; by calc
    false                ; by bottom-intro(4, 3)

The lines `load propositional` and `use false` are as short. The option `kurt --foundation` names
the `use` that a result rests on, and `--strict` refuses every `use` outside the theories.

#### An axiom to opt into

A theory can name an axiom without assuming it. A `def` of a statement without parameters names it,
and a file that wants the axiom says `use` with that name. The theory `set.kurt` does this for the
axiom of choice:

    def AC  ⇔  ∀ $F ((∀ $A ∈ $F ∃ $x ($x ∈ $A))  ⇒  ∃ $B ∃ $h ($h : $F → $B ∧ ∀ $A ∈ $F ($h($A) ∈ $A)))   "axiom-of-choice"

A file that loads `set` gets the name `AC`, not the axiom. The line `use AC` assumes it, and a line
that needs it unfolds the definition (`by axiom-of-choice(2)`, with `use AC` on line 2). Every
result that rests on it lists `use AC` in its foundation (`kurt --foundation`). So a proof that uses
choice says so, and `--strict` refuses `use AC` like every other `use`. The `def` itself is
conservative, since it adds a name and no fact about sets. The bound variables of such a statement
are written with names that the theory gives no sort. So it is `$h`, not the `$f` of `set.kurt`,
which `set $f` makes a set. A binder ranges over the sort of its variable (§5), and a file that
restates the axiom would otherwise get a different one.

A schema is defined in the same way, with a statement parameter. This is the replacement of
set.kurt:

    prop replacement 0 1
    def replacement(%F)  ⇔  ∀ A ((∀ x ∈ A ∃! y (sub $p (x, y) %F))  ⇒  ∃ B ∀ y (y ∈ B ⇔ ∃ x ∈ A (sub $p (x, y) %F)))   "replacement"

A file opts in with `use replacement(%F)`. With `%F` free, this one `use` stands for every formula,
which is the schema. Its foundation and `--strict` treat it like `use AC`. The formula `F` speaks of
the pair `(x, y)`. An instance reads `snd (x, y) = g(fst (x, y))`, and "fst" and "snd" make it
`y = g(x)`. A formula of two variables needs nested `sub`s (proofs/set-theory/replacement-image.kurt).

#### Where `use` may stand

The line `use` adds `EXPR` to the theory as an *axiom*, accepted without proof. It is allowed only
at the top level of a file, or inside a `sandbox` or `expect`, whose content is discarded. It is not
allowed inside a `proof`, `assume`, `case`, `let` or `pick`, where the result would look proved
although it rests on the axiom. For example, `assume A` with `use B` inside would give `A implies B`
"by impl-intro". Axioms are stated before the proof, and `todo` (§6.3) leaves a step open. The same
holds for `chain`, which makes axioms, for `load` and `inline`, and for every declaration of grammar
(`infix`, `prefix`, `postfix`, `brackets`, `arity`, `binder`, `flat`, `sym`, `alias`, `sort`). They
are not allowed inside a `proof`, `assume`, `case`, `let` or `pick`
(`EvalError: \`inline\` is not allowed inside \`assume\``), but they are in a `sandbox` or
`expect`, and they are declared before the proof. For the declarations of grammar, the reason is
not only that a result would look proved. A notation that a formula uses is fixed for good wherever
that formula is visible, also after the block, so it was never scoped to the block (§11.2). A `def`
is allowed in a block, where it is local to the block (see below).

#### Labels

A string at the end of a `use` is its label. The label is shown on the output line of the `use`, in
later references and in error messages, instead of a bare line number. When the axiom contains
declared named variables, the output also shows the stored schematic form in a comment `; schema:`:

    var x, y, ⋆
    notation _⋆_ 70 70
    use x ⋆ y = y ⋆ x "comm"
    ; schema: $x $op $y = $y $op $x

Statement variables get `%` names, term and function variables get `$` names, and a symbolic
operator variable gets a readable name such as `$op`. These names are stable names for display.
They are no declarations, and they are not written into saved Kurt source. The command
`format source` still shows the input line as written, without the annotation. The listings of
formulas (`use` without arguments, and `theory`) repeat the annotation. The label also decides
whether `EXPR` is *exported* when this file is loaded elsewhere (§8.2). A fact marked `local` keeps
its label for display but stays private to this file. The keywords `show`, `proof` and `qed` (§7)
and `def` follow the same rule. The label of a `def` decides whether the symbol it introduces can be
exported through it, and the label of the `show` of a theorem is carried to the proved formula.

The rules of the theories follow a convention for their names, and some rules keep other names,
since a new name touches every proof that cites them. A law of an operator is named
`OPERATOR-PROPERTY` (`add-identity`, `times-commutative`). A relation has `-refl`, `-sym` and
`-trans`. The rules of a connective, a quantifier or a structure end in `-intro` and `-elim`
(`and-intro`, `exists-elim`, `group-inverse-in`). The words are joined by hyphens and written in
lower case. A theory puts its own prefix in front only where two theories have the same law
(`complex-`).

A free `%` or `$` variable in an axiom of `use` or `def` means "for any value of this symbol". So it
is easy to write an axiom that is far stronger than intended. The line `use %A` asserts that every
statement is true. The line `use %A implies P`, with `%A` not in `P`, makes `P` derivable without
any condition, since `%A` unifies with anything. Kurt prints a `Warning:` to stderr when a `use` or
a `def` has one of these shapes. It is no error, since such an axiom is sometimes written on purpose.
Section 6 of `doc/kurt-soundness.md` explains it and its limits. It catches only a few patterns of
form, not every equivalent way to write them.

#### What `def` checks

A `def` is a `use` that introduces one *new* constant by an equation (`=`) or an equivalence
(`iff`), the only two operators at the top that `def` accepts. One new symbol must stand on the
*left side*, as in `def x = 18` or `def $a ∩ $b = { $c ∈ $a | $c ∈ $b }`, where infix notation puts
the new operator between its arguments. The left side must be the new symbol itself, or that symbol
applied to distinct variables, possibly curried. A new symbol as an argument of an existing operator
is not supported. So the definition is `def injective($f) iff ...`, not `def $f is injective iff ...`.

The new symbol must not occur on its own right side, also not through an alias. It must not have
declarations of meaning yet, such as `calc`, `flat`, `sym`, `chain` or `binder`. Definitions
separated by commas are checked from left to right. So `def p iff true, q iff p` is allowed. Defining
the same symbol twice, or a symbol that an earlier entry already used, is not. A refused line adds
no definitions or declarations.

On the right side, a symbol that wasn't declared is introduced as on any line (§3.4). It is a
constant, reported as `const g ; added constant`, and an error with `--strict`. The line
`def r = g b` with a new `g` only names the term `g b`, whatever `g` is, so the definition stays
conservative. A declared operator isn't new, even before its first use, such as the comma of
`def q = ⟨b, b⟩`. The right side has no variables besides those of the left side. A definition is
safe, so that it can't make the theory contradictory, only if `=` and `iff` have their usual
meaning. So `def` requires them to come from the theories of Kurt: `load equality` for `=` or
`load propositional` for `iff` first. An `iff` or `=` declared in another way is refused. Once these
checks pass, the defining equation is stored as a fact and can be used for rewriting and inference
like an axiom of `use`. Its provenance stays `def`, since the reason to admit it is different: the
checked extension is conservative, not one more assumption. Both `use` and `def` without arguments
print everything stated by them so far.

#### `def` inside a block

A `def` may also be written inside a `proof`, `assume`, `case`, `let` or `pick`, also with
`--strict`, since it is conservative by its form. There it is local to the block. The new symbol is
a constant of the block, and the symbol and its defining fact are gone when the block closes. The
right side may mention the constants of the block, so a `def` can name a term about the `let`
constant or the `pick` witness (with `calc on`, proofs/debug/def-in-a-block.kurt):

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

A local function, `def sq($y) = $y * $y + 3`, works in the same way, with its parameters as
variables, as at the top level. The result of the block must not mention the defined symbol. The
result is its last line, made into `A ⇒ L` or `∀ x L`, or `L` itself after `pick`. The error says
`ProofError: \`w\` is defined in this block (line 4), so the result of the block can't mention it`.
Otherwise `let x` with `def k iff P x` as the last line would give `∀ x (k iff P x)`, which makes `k`
mean `P c` and `P d` at once. A `def` at the top level is exported with its label, and one in a
block never is. After the block the name is unknown again, and a later block may define it anew
(`def t = 3` in one proof, `def t = 4` in the next).

#### `inline`: a definition applied while reading

A `def` is a fact, and using it is a step. From `x > 0` to `0 < x` takes a line, and inside a
formula a rewrite. Where two notations should be the same, `inline` defines the new symbol by what
it is read as:

    inline $a > $b   iff  $b < $a          ; number.kurt (also `>=`)
    inline $a ≠ $b   iff  not ($a = $b)    ; equality.kurt
    inline $A ⊃ $B   iff  $B ⊂ $A          ; set.kurt (also `∉`)
    inline sq $x     =    $x * $x          ; a term

Each use of the symbol is read as the right side, with the arguments for the variables, so the
symbol is in no stored term. The line `x > 0` *is* `0 < x`, a rule written with `<` applies to a
line written with `>`, and nothing has to be switched. Kurt prints the stored term (`0 < x`). The
checks are those of `def`. The left side is a new symbol, used nowhere yet, alone or applied to
distinct variables. Its syntax, `notation _>_`, may be declared before. The right side has only these
variables, not the symbol itself, and no binder, since a binder could capture an argument. There,
`def` is the right tool. The operator is `=` for a term and `iff` for a formula. A parameter may also
be a tuple of variables, as in `inline child($x, $y) iff parent($y, $x)`, and an argument must then
be a tuple of that length. The command `inline` without arguments lists the inline definitions,
which are exported with `load`.

Not every `def` is an `inline`. The keyword `inline` is for notation, the same thing written
differently: a converse relation (`>`, `⊃`, `child`), a negation (`≠`, `∉`) or a short abbreviation
of a term. A `def` gives a concept a name that one reasons with, such as `subspace(U)`, `even n`,
`group(G, _⋆_, e, ι_)` or `orthogonal(x, y)`. Inlined, such a name would disappear from every line
and from the output of Kurt, which prints the stored term. The formulas would grow, the search would
get slower with more places where rules fit, and the step "by definition", which a reader of a proof
wants to see, would be gone. Most definitions also contain a binder (`even n ⇔ ∃ k ...`), which
`inline` refuses. So `def` is for what has a name of its own in mathematics and theorems about it,
and `inline` for another way to write the same thing (keywords/48-inline.kurt).

### 6.3 `todo`

    todo          ; admit the next step (a claim, or the goal at `qed`)
    todo EXPR      ; admit EXPR specifically, and add it to the theory

A `todo` lets a proof go on although a step is not justified, and the file still finishes. Instead
of `Proof checked`, Kurt then says `Proof almost checked: N todos.` and lists the file and line of
every `todo`. It is meant for developing a proof step by step, or for handing out a skeleton with
gaps left as exercises. A later step that uses an admitted line cites it as `6 (todo)`. This holds
also with `--all-errors`, where a line that fails is admitted so that the check can go on.

#### 6.3.1 Definitions, axioms, admitted statements and derived theorems

The way a formula enters the theory decides its status. Its label does not:

| Source form | Status | What Kurt checks |
|---|---|---|
| `def name = term` or `def predicate(...) iff formula` | conservative extension by a definition | The conditions on the form in §6.2. This extends the vocabulary without adding an assumption in the old vocabulary. |
| `use EXPR "label"` | axiom | `EXPR` is well formed and a statement. Its truth and consistency are assumed. This includes recursive and other defining axioms. |
| `todo EXPR` or a step admitted by `todo` | admitted, unfinished | Enough syntax and bookkeeping to go on checking. The file stays visibly unfinished. |
| `show EXPR "label"` followed by `proof` ... `qed` | derived theorem | Every step of the proof and the final goal. `show` announces the claim, and the theorem enters the theory when `qed` succeeds. |
| `EXPR "label"` as an ordinary line | derived theorem | Kurt derives the line from the facts in scope, and the kernel checks its certificate. |

In this example, all four labels are only names, and they do not change how the line is admitted:

    def square($x) = $x * $x              "square-def"       ; definition
    use fact(0) = 1                        "factorial-def"    ; axiom
    todo P                                 "future-theorem"   ; admitted, unfinished
    P implies P                            "identity"         ; derived theorem, if the line checks

So `use ... "something-def"` stays an axiom, and a proved theorem does not become an axiom because
its label says `axiom`. A label decides how a fact is cited and, if the fact is not `local`, whether
`load` exports it (§8.2). It does not change the provenance of the fact. This matters when a theory
is audited. A checked proof proves its conclusion relative to the axioms of `use`, the defining
axioms, the meaning of the calculator and any `todo`s on which it depends.

### 6.4 `theory`

    theory              ; print every formula, at every open level
    theory OP            ; print only formulas whose top-level operator is OP

The command `theory` shows the facts in scope, on every open level of the proof, or only those
whose operator at the top is `OP`. It reads the theory and changes nothing, so it can stand
anywhere in a file or be typed in the shell.

### 6.5 `cert`

    cert 17             ; the certificates of line 17 of this file (or of the shell)
    cert 17, 18
    cert 12-15          ; the result of the block of lines 12 to 15 (`; 12-15 by impl-intro`)
    cert                ; those of the last line with a step

The comment after a checked line, such as `by forall-cond-elim(8, 9)`, is a short form of the
*certificate* of the line. This is what the kernel checks again, on its own, for each step
(`doc/kurt-soundness.md` §9). The command `cert` shows it in long form. It gives the rule and how it
is read, as a fact or as premise ⇒ conclusion, the values of its variables, the new variables for
`∀`s and the facts that match the premise. For a block that closes, it gives the block and its last
line. The kernel checks every step. If it ever rejects a step that the search found, which would be
a bug in Kurt, that is a `KernelError`, which stops the file and can't be caught by `expect`.
Variables are shown with the names they were written with (`$a`, `%A`, `x`), and numbered where
several of them have the same name (`$x1`, `$x2`). A line that failed has no certificate. A line
that closes blocks by dedenting also has the certificates of the closings. In a file, the output
shows the line `cert ...` itself with its number, as every line, and the certificates below it.

## 7. Goal-directed proof: `show` / `proof` / `qed`

    show EXPR              ; show EXPR "label"
    proof
        ...
    qed

The keyword `show` states a goal without proving it yet. A matching `proof` must follow it, at once
or after other statements, and `proof` refuses to open if there is no open `show` on the current
level. Inside the `proof`, a proof may have any number of steps, each checked like a statement at
the top level. Closing the block *derives the goal of the `show` again*, from everything true at
that point. It doesn't compare the goal with the last line of the block. So a block whose last line
looks unrelated to the goal still closes, as long as the goal can be derived by then. If the goal
can't be derived, the block does not close. The error is a `ProofError` at the `show`, where an
editor marks it, and it says where the proof ends and what is missing, as in
``the proof of `A and C` (line 4) ends at line 7 without reaching its goal -- can not derive `C` ``.
This is so whether `qed` or a dedent closed the block.

The `qed` is optional, since a dedent alone closes a `proof` block in the same way (§9). A written
`qed` also checks that it closes a `proof` and not another kind of block, and it shows where the
proof ends. Either way, `qed` must line up with the indentation of the `proof` or `show` that it
closes. The dedent tells Kurt how many nested blocks to close, so one `qed` can close several at
once. This is the same in a file and in the interactive shell (§9). The end of a file closes the
blocks still open, like a dedent, and a proof whose goal isn't reached there is a `ProofError` at
its `show`. A `qed` that isn't written is shown as a derived line right after the last line of the
proof (`qed ; 7a by or-intro(7)`), and an editor shows it at that line.

## 8. Building the theory: hard-coded core vs. loaded theories

### 8.1 What's hard-coded (needs no `load`)

A new session starts with the syntax of `minimal.kurt` already declared. This is the space, the
comma, the brackets `(` `)`, `implies`, `and`, the constant `true` and the substitution operator
`sub`. The comma makes `a, b, c` one list, and `(a, b, c)` in round brackets is a triple (§4.3). The
term `sub $x $a %A` is "`%A` with `$a` put in for `$x`". It is allowed only in `use` and `def`, to
write schemas of axioms like "forall-elim" or "equal-elim", and it is not nested. A rule about two
variables is applied twice, one variable at a time. Where the search finds `$a` and `%A` for a given
formula, the hole `$x` is a part of it, a statement or a term. It is an operator only if the
operator gives a term ("Where the hole of `sub` may be" below). The quantifiers `forall` and
`exists` come with `load logic` (see below). Besides this syntax, Kurt has these rules built in,
not as axioms of `use` that a file could remove:

- *"top-intro"*: the symbol `true` is always provable.
- *"impl-elim"* (modus ponens): given `A` and `A implies B` anywhere in the theory, `B` is
  derivable.
- *"and-intro"*: given `A` and `B`, each provable, `A and B` is derivable. In the other direction,
  a claimed conjunction is split into its conjuncts, and each is derived on its own.
- *"not-intro"*: closing an `assume` block (§9.1) whose last derived line is `false` gives the
  negation. This rule is used only when such a block closes.
- *An `iff` as an implication*: a fact `A iff B`, for example from `def P iff ...`, is used
  directly as `A implies B` and as `B implies A`, without a rule. This holds for the symbol with
  the role `equivalence`, the `iff` of propositional.kurt (`builtin`, §10).
- *"case-elim"*: closing the `case` blocks of a disjunction (§9.1) gives the goal. The rule
  "or-elim" of propositional.kurt justifies it, for any number of alternatives.
- *"chain-trans-R/S"*: the rules of transitivity that a declaration `chain` makes (§4.6).
- *"by calc"*: with `calc on`, a claim that computes to `true`, or to a fact, follows by the
  calculator (§10).
- *"forall-elim"*, with `load logic`, without a step of its own. Every formula added to the theory
  has its *outer* universal quantifiers stripped. The bound variable is replaced by a new variable
  that unifies freely, as if it had been written as a `$` schema. So `use forall x (A x)` already
  derives `A a` for a given `a`, without a step "forall-elim". The same holds for "forall-intro",
  when a `let` block closes, and for "exists-elim", when a `pick` block closes.

The axiom "forall-elim" of `logic.kurt` still exists, for steps written out and for the cases that
the stripping doesn't reach, a `forall` that isn't the outer operator of a stored formula. Only a
`forall` *without* a condition is stripped. So `∀ $x > 0 P($x)` stays as it is and is used by the
rules of logic.kurt for conditions (§4.4).

#### Where the hole of `sub` may be

A rule like "equal-elim", `($a = $b) ∧ (sub $x $a %A) ⇒ (sub $x $b %A)`, rewrites a formula by
cutting a hole `$x` into it. The hole is a part of the formula that is a term or a statement, never
an operator on its own. An operator is not an object (§5.3), so no equation names one. The line
`use f = g` for two function symbols (`arity f 1, g 1`) is a type error. An equation of their
values rewrites `f a`, and the hole is the term `f a`:

    load equality, logic
    const f, g, a
    arity f 1, g 1
    prop R
    arity R 1
    use ∀ x (f x = g x)
    use R (f a)
    R (g a)                     ; by equal-elim(6, 7)

An operator whose result is a statement, such as `=`, `∧` or a predicate `P` with `prop P` and
`arity P 1`, is on its own neither a term nor a statement. It becomes a statement only when it is
applied to its arguments. So the hole is never the `=` of `c = c` (doc/kurt-soundness.md §8.40). Cut
there, "iff-subst" would turn `R ((¬¬(=)) c c)` into `R (c = c)`. A bare operator of this kind
where a statement is required is a type error. This includes an equivalence of two predicates:

    load propositional
    prop P, Q
    arity P 1, Q 1
    use P ⇔ Q                   ; TypeError: arg number 1 of `iff` must be a statement, but `P` is
                                ; an operator without its arguments -- apply it to its 1 argument, e.g. `P a`

The equivalence is stated for the arguments instead, as `use ∀ x (P x ⇔ Q x)` with `load logic`,
and then `P a` gives `Q a`. A binder (`∀`, `∃`) is no hole either. An operator variable
(`var ⋆` with `notation _⋆_`) is a different thing. It matches an operator by itself, through the
unifier (`⋆ := +`), not as a hole.

#### The quantifiers and what is not built in

The quantifiers are declared in `logic.kurt`, which gives them their roles
(`builtin forall universal, exists existential`, §10). Kurt strips the outer quantifiers, closes
`let` and opens `pick` only with the binders that have these roles. So the core has no quantifiers.
A file for propositional or modal logic doesn't need them, and a deep embedding may use the words
for something else. Without `load logic`, `let` (over terms) and `pick` say that they need it.

The rule "and-elim", which splits a proved `A and B` into `A`, is *not* built in. A file states the
instance it needs as a `use` axiom, or it says `load propositional` for the general rule. A general
schema of restatement (`%A implies %A`) and a general schema "impl-intro"
(`(%A implies %B) implies (%A implies %B)`) are not built in either. So a bare `A implies A`, with
nothing else known, is not derived from nothing. A proof of the instance with `show`, `proof`,
`assume` and `qed` gives it. Restating a fact already proved needs no such rule, since
"impl-elim" covers it as an implication without premises.

The file `minimal.kurt` is the core itself. Kurt reads its declarations when it starts, before
anything else, and freezes them. Only the parse rule of `local` and the internal marker of bound
variables are made in `kurt.py`. The core is never loaded, and `load minimal` is an error ("is the
core, which every file starts with"). It declares no aliases. The theory `propositional.kurt` adds
`⊤`, `⇒`, `∧`, `∨` and `¬`, and `logic.kurt` adds `∀` and `∃`.

### 8.2 `load` and the theory library

    load NAME               ; load "path/to/name.kurt"
    load NAME1, NAME2, ...

The keyword `load` searches in this order: the directory of the loading file (or the current
directory, from the command line or the shell), then any directory given by `-p` or `--path` on the
command line, then the theories that come with Kurt (`src/kurt/theories/`). The extension `.kurt`
is added if it is missing. A theory of Kurt can't be shadowed. The line `load propositional` always
loads the `propositional.kurt` of Kurt, and a file `propositional.kurt` found earlier on the search
path is an error that says to rename it. The keyword `def` and the checks built on the theories rely
on their content. A name with a directory, as in `load ./propositional` or
`load lib/propositional`, is a file of your own, as written. It is not trusted, so under `--strict`
it may not `use` anything. A text checked through the library (`check_text`, the editor of the
playground) that is a theory of Kurt word for word is trusted as that theory, under any name.

The symbols declared by a *trusted* theory are *frozen*. A trusted theory is one that comes with
Kurt or one found through `-p DIR`. No other file can declare its symbols `flat` or `sym`, or put
them into a `chain` in a way that derives something new about them. So `chain ≠`, which would make
`≠` transitive, is refused, and `chain = lt` for a relation `lt` of the file is fine. A frozen
operator may be combined with the operators of the file if the frozen ones come first, so that the
conclusions of the chain use the later operator, and if they are already chained in this way in
their theory.

A file that has *finished* loading is not loaded again. Kurt tracks this per level, and a level
inherits it from the levels above. So `load propositional` twice in a row, or from two files that
both depend on it, does nothing the second time. It is logged as `already loaded, skipped` and makes
no duplicate axioms. A file that is still *in the middle* of loading forms a cycle, as when `a.kurt`
has `load "b.kurt"` and `b.kurt` has `load "a.kurt"`. Kurt tracks this separately and raises
`EvalError: circular \`load\`: ...` instead of recursing forever. The end of a loaded file closes
the blocks still open in it, as a dedent does (§7, §9). An `assume`, `let`, `pick` or `case` gives
its result, and a `sandbox` is discarded, so nothing half open reaches the loading file. A `proof`
whose goal isn't reached by then, or a `show` without a proof, fails the whole `load`.

#### Each file is checked on its own

A loaded file is checked in a new context, one level deep, inside a `sandbox` of its own that
`break` can't close and `summary` doesn't list. The main file is checked in the same way. The
context is the core (§8.1) and the files that the file loads itself, and nothing of the file that
loads it: not its facts, its declarations or its `calc on`. So a library can't use a fact without
loading the file it comes from, and the order of two `load`s doesn't change what either of them
proves. What the file exports (below) is then added to the loading file. A symbol that both know
must mean the same in both. Its declarations may not contradict each other, though one side may
have more, as when number.kurt binds the `=` of equality.kurt to the calculator. If the symbol is
defined by a `def`, it must be the same `def` on both sides, since a `def` is conservative only for
a new symbol. So `const f` with `use f = 1` here and `def f = 2` in the loaded file is an error. A
fact that two loaded files both pass on, from a file that both of them load, is added once.

A `load` can make the axioms of the file contradict each other. A loaded theory adds facts about
symbols that the file may already use, and the facts hold for the earlier lines of the file too.
After `use false` and then `load propositional`, the `false` of the file is the one of
propositional.kurt, so its "bottom-elim" proves any statement from line 1. This is the same as
loading first. The checks above make sure only that a symbol means the same on both sides, not that
the axioms of the file agree with those of the theory. The axioms of a file are its own
responsibility, and `kurt --foundation` lists them.

#### A symbol is declared by one file only

The declarations of a symbol, such as `notation`, `arity`, `binder`, `flat` and `sym`, come from
the one file that declares it. Kurt remembers which file this is, and the information travels with
the exports. If two files declare the same symbol, they can't be loaded together, in either order,
directly or through other files. An operator is declared by its shape (§4.3). A file declares `_-_`
or `-_`, `_:_` or `_:_→_`, not the token `-` or `:`. So two files may share a token in different
shapes. The `M : A` of lambda.kurt (`_:_`) and the `f : A → B` of set.kurt (`_:_→_`) are loaded
together. After `:`, the argument is read with the power of `_:_`. If `→` follows, the term is
`f : A → B`, and otherwise it is `M : A`. Shapes that can't be read in one way are refused when they
meet. These are a different power before the same first token, and a shape that ends where another
one goes on with an argument (`_!` and `_!_`). A fixed token inside one shape may be an operator of
its own in another, since it ends a hole of its shape only at its own depth. The error reads:

    EvalError: `+` is declared in `number.kurt` and in `field.kurt` -- a symbol
    is declared by one file only, so these two can't be loaded together (see doc/kurt-ref.md `load`)

The reason is that the laws of a theory hold for everything written with its operators. The theory
number.kurt says `$a * $b = $b * $a` for every `$a` and `$b`, and a theory of matrices that declares
its own `·` or `+` must not get these laws. So the theories divide as follows:

- *Numbers* (ℕ, ℤ, ℚ, ℝ): `load number`, or `natural`, `divisibility`, `interval` or `analysis`,
  which load it.
- *Linear algebra*: a structure that declares its own operators, like `field.kurt`,
  `vectorspace.kurt` and `proofs/mafi1/matrices.kurt`, not together with number.kurt.
- *Groups*: `group.kurt` takes its operation as an argument (`group(G, _⋆_, e, ι_)`), so it goes
  with either.

#### A theory loads what it uses

A file gets the symbols of the files that its loaded files load. After `load natural`, `∀` from
logic.kurt and `+` from number.kurt are there. But a theory that relies on this breaks when the file
in between stops loading them. So a trusted theory, one that comes with Kurt or one from a `-p`
directory, gets a note for a symbol of a theory that it doesn't load itself:

    ; note: `forall` comes from `logic.kurt`, which this file doesn't load itself --
    ; `load logic` makes it independent of what the other files load

The theories that come with Kurt load everything they use, and a test checks this. For a proof this
isn't noted, so `load number` and then `=` is fine. The option `kurt --deps` lists such symbols for
any file (§1).

The same file reached twice, as when two files both load number.kurt, is one declaration, not two.
In one run of Kurt, a file is checked once and its exports are reused, as long as neither it nor a
file it loads has changed. Only the file you check is always checked again, since it prints its
steps. The command `load` without arguments lists every file loaded so far, level by level.

#### The theories

These are the theories that come with Kurt (`src/kurt/theories/`), with roughly what each adds.
Each one declares what it needs by its own `load` lines:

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
| `complex.kurt` | complex numbers: the sort `complex` (`real ⊂ complex ⊂ set`), `+ - * / ^` overloaded on `real` and `complex` (§5.2: the least sort of a term; `<` stays on `real`; `^` with the laws for a natural-number exponent, "complex-pow-succ"), the unit `i` (`builtin i imaginary`: `calc on` computes exactly with Gaussian rationals, `i * i` is `-1`, `(1 + i) ^ 2` is `2 * i`), the set `Complex` (`ℂ`, `\C`), the laws of a field for every complex number ("complex-distrib-add", ...), `re`, `im`, `conj`, the modulus `cabs` (not `abs`: a signature has one sort at all its places, §5.2) with their laws; `kurt --lean` with Mathlib's `ℂ`, every rule proved there | `number`, `natural` |
| `group.kurt` | groups: `group(G, _⋆_, e, ι_)` defined by `closed`, `associative`, `identity`, `inverse`; rules for single steps ("group-associative", "group-right-inverse", ...); theorems: the identity and the inverse are unique, `ι (ι a) = a`. Also `abelian(G, _⋆_)` and `abeliangroup(G, _⋆_, e, ι_)` (`group` and `abelian` together), with "abeliangroup-commute". `⋆` (`star`) and `ι` (`iota`) are operator variables, so it all holds for any group, e.g. `group(R, _+_, 0, -_)` | `set` |
| `finite.kurt` | finite sets: `injective`, `surjective`, `bijection(f, A, B)` (set.kurt's mappings), their composition set.kurt's `g ∘ f`, the numbers below n `below(n)` = {0, ..., n - 1}, `hassize(A, n)` (A has n elements: a bijection from `below(n)` onto A), `finite(A)` and `size(A)` (the n with `hassize(A, n)`, logic.kurt's `the`; "size-of"); theorems: ∅ has 0 elements, `{a}` 1, adding a new element adds one, removing one removes one, the number is unique, a bijection keeps it, disjoint unions add up (and differences), a subset has at most as many, subsets, unions and bijective images of finite sets are finite. One axiom, "nat-number" (an element of `Nat` is a number) | `set`, `natural`, `interval` |
| `field.kurt` | a field `K` with `+`, `·`, `-`, `inv`, `0`, `1` (`+` flat and sym, `·` flat): every axiom for the elements of `K` (`$a ∈ K`), the field axioms (K1)-(K9), with English names ("plus-commutative", "distributive", ...); theorems: the identities and inverses are unique, `0 · λ = 0`, no zero divisors, `x² = 1` only for `±1`; subtraction `λ - μ` with "minus-def", "minus-minus", "minus-of-plus", "minus-of-minus"; "zero-plus", "times-one", "minus-distributive" (`λa − μa = (λ − μ)a`), "difference-nonzero" (`a ≠ b ⇒ a − b ≠ 0`), "product-one-nonzero" (`a · b = 1 ⇒ a ≠ 0`). Its own `+`: not together with number.kurt | `set` |
| `vectorspace.kurt` | vector spaces over `K`: `vectorspace($V)`, the (V1)-(V8) for the elements of `$V`; `+`, `·`, `-`, `0` shared with the scalars; theorems: the zero vector and the inverse are unique, `0 · x = 0`, `(-1) · x = - x` | `field` |
| `matrix.kurt` | vectors and matrices as literals (`[1, 2]`, `[[1, 2], [3, 4]]`, one row per line), computed exactly with `calc on`: `+`, `-`, `·`, `transpose`, `det`, `=`, `≠` (and `/` of numbers). Its own `+`: not together with number.kurt | `equality` |
| `analysis.kurt` | subtraction for ε/2 arguments ("sub-def": `a - b = a + (-b)`, "sub-split", "sub-add", "sub-mul", "sub-zero", "double", "halves", "le-mul-nonneg"), `abs`, finite sums `sum i (a, b) T`, `max`/`min` and `sup`/`inf` of `T` over the `v` with a condition, `argmax`/`argmin` over a set (*some* place of the maximum, `argmax $v ∈ A T`), limits `lim v a T` (also with a condition, `lim $v > 0 0 T`) by ε and δ; only introduction rules, since these functions give a value also where the maximum, supremum, or limit doesn't exist; `tends v a L T` ("T tends to L for v → a": the limit exists), "tends-def", "tends-lim", "tends-unique" and the limit laws ("tends-add", "tends-mul", ...) | `natural` |
| `continuity.kurt` | only the definitions of `cont x a T`, `diff x a T`, `deriv x a T` by ε and δ ("cont-def", "diff-def", "deriv-intro"), which derivative.kurt loads -- without the rules, a proof goes through ε and δ; "cont-tends": continuity by `tends` | `analysis` |
| `sequences.kurt` | sequences and series: `converges n L T` (by ε and N), its value `lim n ∈ Nat ∞ T` (analysis.kurt's `lim`, its point widened to `ereal`; "converges-lim"), "converges-unique", the limit laws, "archimedes"; `series i a T` (the limit of the partial sums, "series-def", "series-intro"), the geometric series ("geometric"); the limits ∞ and -∞ (sort `ereal`, the set `EReal`, ℝ̄): `converges n ∞ T` ("converges-infinity", "converges-minus-infinity"), "infinity-no-limit", ∞ and -∞ are no numbers ("infinity-not-real") | `analysis` |
| `derivative.kurt` | continuity `cont x a T`, differentiability `diff x a T` and the derivative `deriv x a T` (of `T` in `x` at `a`), defined by ε and δ in continuity.kurt ("cont-def", "diff-def", "deriv-intro"); the rules of differentiation (constant, `x`, sum, difference, constant factor, product, quotient, natural powers, chain rule), each with the differentiability it needs; differentiable implies continuous; Fermat ("deriv-max", "deriv-min"), the mean value theorem | `continuity` |
| `integral.kurt` | the Riemann integral `integral x (a, b) T` and `integrable x (a, b) T`: its value as the limit of Riemann sums (for an integrable `T`), continuous functions are integrable; linearity, constants, splitting the interval, `(b, a)`, monotonicity; the fundamental theorem of calculus, both parts ("ftc-diff", "ftc-deriv", "ftc") | `derivative` |
| `modal.kurt` | classical normal modal logic T: formulas are terms built with `→`, `⇔`, `∧`, `∨`, `¬`, `□`, `◇`, `⊥`; `⊢ A` says that A is a theorem, `empty ⊢ A` the same with an empty list of assumptions; the propositional rules for theorems, K, T, duality, distribution, modus ponens, and necessitation | (none) |
| `lambda.kurt` | simply typed lambda calculus: complete syntax-directed typing for a de Bruijn representation, readable named binders `λ`, compatible beta reduction `↦`, and call-by-value evaluation `⇝` | (none) |

The theory `modal.kurt` is the modal logic that comes with Kurt. A modal formula is a term of Kurt,
not a statement, so its metavariable is `$A`. The connectives of the object logic, such as `→`, `∧`
and `□`, only build such terms. The judgment `⊢ $A`, a statement, says that the term is a theorem of
the object logic. So necessitation is the ordinary schema `(⊢ $A) implies (⊢ □$A)`, and modus
ponens of the object logic has the two premises `⊢ $A` and `⊢ ($A → $B)`. The turnstile is declared
both prefix and infix. The prefix `⊢ A` means that `A` is a theorem, the infix `G ⊢ A` means that `A`
is derivable from a represented context, and two rules make the prefix form the same as `empty ⊢ A`.
The directory `proofs/logic-encodings/` contains a small sequent calculus, an experiment with
ordered resources without exchange, weakening or contraction, simple type theory (`hol.kurt`) and
second-order logic (`second-order-leibniz.kurt`).

The theory `modal.kurt` declares the optional sort `formula` for the formulas of modal logic. So a
modal formula can't be written as a claim by itself, and `use □P → P` is an error. A claim is
`⊢ A`, "A is a theorem". The theory declares `∧`, `∨`, `¬`, `⇔` and `→` as the constructors of its
formulas. So it can't be loaded together with `propositional.kurt` ("`¬` is declared in `modal.kurt`
and in `propositional.kurt`") or any theory that loads it, nor with `lambda.kurt`, since both declare
`⊢`. Kurt has no namespaces that would allow this (§11.2).

Necessitation is sound because a modal formula is a term. As a schema over statements,
`%A implies □%A` would also apply below an assumption. The core declares no aliases (§8.1), so
`modal.kurt` can declare the symbols `∧`, `∨` and `¬` as constructors of formulas.

The theory `lambda.kurt` is another deep embedding. Its sorts `type`, `term`, `index`, `ctx` and
`typing` refuse malformed judgments of typing before the search. The de Bruijn terms `at zero`,
`at (succ zero)` and `abs A M` give complete rules for variables, weakening, abstraction and
application, with explicit contexts. These judgments are written `Γ ⊢ M : A` as usual, and the
prefix form `has Γ M A` has the same rules. The theory also has readable named terms. The `λ` is a
binder of Kurt, so terms that are the same up to renaming of bound variables match, and its rule
`beta` uses `sub` for substitution without capture. Rules for application in context give weak beta
reduction `↦`, and `⇝` is a deterministic relation of call-by-value, from left to right, with
explicit values. The examples include an instance of preservation and a finite diamond of
confluence. Preservation and Church–Rosser in general need induction over encoded derivations, and
a lemma of substitution or parallel reduction, which the first-order theory does not give by
itself. For named terms, Kurt has several sound rules of typing, not the full rule of abstraction
with a hypothetical context. The de Bruijn representation has the general rule without extending
the language (`tutorial/27-type-and-reduce-lambda-terms.kurt`). The theory lambda.kurt is loaded
together with set.kurt, since its `M : A` is the shape `_:_` and the `f : A → B` of set.kurt is the
shape `_:_→_` (above). It is not loaded with modal.kurt, since both declare `⊢`.

#### What gets exported

Not everything that a loaded file declares becomes visible to the file that loads it. In short:

| A `load` brings | Stays in the file that wrote it |
|---|---|
| its facts (`use`, `def`, proved theorems) that carry a label not marked `local` | a fact without a label, or labelled `local` |
| the symbols those facts mention, with everything known about each: fixity, arity and shape, `prop` places, sorts, `binder`, `flat`, `sym`, `alias`, `tex`, `lean` | a symbol that only local facts mention and the file doesn't declare at its top level (its name is free again for the loader) |
| the symbols the file declares at its top level without `local` (`const`, `prop`, `notation`, `arity`, `binder`, `flat`, `sym`, `alias`, `chain`, a sort's signature): its vocabulary | a declaration with `local` at its end (`const helper local`), a declaration inside a block |
| the symbols bound to the calculator (`builtin`), `inline`, `tex` and `lean` symbols | `var` (a loaded `var n` never makes the loader's `n` a variable; the exported schemas arrive with internal variables) |
| its sorts, subsorts and the sorts of the elements of its sets; its chains whose relations are all exported; its open `todo`s | the constants Kurt added at a first use (`; added constant`), `calc on`, `default` |
| | a `def` written inside a block (§6.2): it is local to the block |

An exported fact that needs a symbol declared `local`, or a `local` definition, is an error when
the file is loaded. The fix is to drop the `local`, or to mark the fact `local` too. The details
follow.

An axiom of `use` or `def` or a proved theorem (`show`, `proof`, `qed`) is *exported* when it
carries a label and the label isn't marked `local` (§6.2), and only then. A fact without a label,
or one labelled `EXPR local "..."`, stays inside the file that wrote it. A symbol is exported when
an exported fact mentions it, or when the file declares it at its top level. A declaration written
out there is the vocabulary of the file: `const`, `prop`, `infix`, `prefix`, `postfix`, `brackets`,
`arity`, `binder`, `flat`, `sym`, `chain`, `alias`, `tex`, `lean` or the signature of a sort. Either
way, all that is known about the symbol travels along, such as its arity and shape, fixity,
statement places, `tex` and `lean`, so it can still be parsed and checked for its types in the
loading file. These are not exported: a declaration with `local` at its end (`const helper local`,
or `prop Q, R local` for the whole line), a declaration inside a block, `var`, since a loaded
`var x` would make the `x` of the loader a variable, and the constants that Kurt adds by itself at
the first use of a symbol (`; added constant`). So a symbol that appears only in local facts and
isn't declared at the top level, or only with `local`, is invisible from outside. Its name is free
for something unrelated in the file that loads this one. A symbol that an exported fact needs but
that is declared `local` is an error, as said above. A symbol bound to the calculator
(`builtin _+_ add`, §10) is exported too, even without a fact that mentions it, since the binding is
an axiom about it (`1 + 1 = 2`, ...). Examples are the literals `[ ]`, `det` and `transpose` of
matrix.kurt. An `alias` travels with the symbol it names, since an alias never appears written out
in a stored formula. Axioms are always stored with the canonical name.

So the two halves of a `def`, the new symbol and the fact that defines it, travel together. If a
`def` is marked `local` but another, exported fact of the same file needs the symbol, the file fails
to load with an error that names the symbol. Kurt neither drops the `local` marking nor leaves the
symbol without meaning in the loading file.

The declaration `var` stays in its file, whatever the labels. Before a formula is stored, each of
its declared free variables is replaced, in the form that proofs use, by a new internal schema
variable. Its local inferred sort does not occupy the printed name in the loading file. So an
exported formula with a label stays schematic. After `var p, q` and `use p and q "pq"`, the fact
can match `A and B` in a file that loads it, even if that file uses the names `p` and `q` as
constants. This also holds for variables in the place of a function or an infix, prefix or postfix
operator. Declarations for the parser, such as `arity f 1` and `notation _⋆_ 70 70`, still travel,
so the notation can still be written, but the role of a variable does not. The original expression
is kept for the source and for display, and the internal names never become part of Kurt source.
The output shows this next to the original `use` as `; schema: ...` (§6.2), with stable `$` and `%`
names instead of the internal ones.

In this example, `helper.kurt` exports two facts and keeps one, and `main.kurt` loads it:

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

So `main.kurt` sees `P` and `R` with their facts. There, `Q` is a new symbol without a fact, and the
last line fails as a claim that can't be derived, not as an unknown symbol.

#### `save`: keep a shell session as a file

    save path/to/file.kurt        ; the quotes are optional, as for `load` (needed for a name with spaces)

The command `save` writes the input lines that were accepted so far to `path`, relative to the
current working directory. In the shell, this is the session without the lines that failed and
without the ones that only show something (`theory`, `cert`, `help`, a declaration without
arguments, ...). In a file, it is the lines of the file so far. The result is ordinary Kurt source,
which proves its results again when it is checked and then gets its certificates in a `.kurtc`
(§1). Nothing is taken over as an axiom. The command `save` needs all blocks closed and no open
`show`, since otherwise the saved file wouldn't load. The `load` lines are kept as typed, so a saved
file finds its theories as the session did, for example relative to the working directory. The name
must end with `.kurt` and must not be the name of a theory that comes with Kurt. The command `save`
works neither with `--strict` nor in a loaded file, since it writes the lines of the checked file or
of the shell, and nothing else.

## 9. Blocks and natural deduction

Every open `proof`, `assume`, `case`, `let`, `pick`, `sandbox` or `expect` opens a new *level* of
the proof. The command `summary` prints where the proof is: the open blocks with what opened them
(`; open: case A`), the claims of open `show`s still to prove, the latest facts and what could come
next. This is the same view that `breakpoint` and `kurt -i` show after stopping (§10), and that the
playground and the editors use. The commands `syntax` and `theory` have a different job, since they
show declarations and facts (§4.8, §4.9). The `const` and `var` declarations of a block and any
axioms stated inside it are gone once the block closes. Only the formula that the closing of the
block gives remains, on the level *above*.

Indentation closes blocks, in the same way in a file and in the interactive shell. A dedent, a line
less indented than the content of the block, closes as many levels as the drop in indentation
implies. Each level closes by its own rule (`impl-intro`, `forall-intro`, ..., below). The shell
has no separate mode for this. It reads the leading whitespace as a file does, so content of a file
pasted into `kurt -i` behaves as when the file is run. To help with typing, the shell at a
terminal starts each line with the indentation of the current block, one level (four spaces)
deeper after a line that opens a block, and a backspace over the indentation dedents by one level.
The shell edits its lines itself, in the same way on macOS, Linux and Windows, without `readline`.
It has ←/→, Home/End, Delete and Ctrl-A/E/K/U/W, the history with ↑/↓ (kept in `~/.kurt_history`),
Ctrl-R to search it and Tab (below). Ctrl-C drops the line, and Ctrl-D on an empty line ends the
shell. A long line wraps, and pasted lines are read one after the other. Not at a terminal, as in a
pipe, the shell reads plain lines.

Two keywords are *optional* alternatives to a dedent, and they work in the same way in files and
in the shell. The keyword `qed` (§7) still needs a dedent, but it also checks that it closes a
`proof`. The keyword `break` (§9.5) needs no dedent at all, and it is the only way other than a
dedent to close a `sandbox`. A file that is run already starts one level deep, inside a `sandbox`
of its own, by the same mechanism that `load` uses (§8.2). The command `summary` doesn't list this
level.

### 9.1 `assume` and `case`

    assume EXPR
        ...
    (closes by dedenting, or `qed`/`break`)

The keyword `assume` opens a block that adds `EXPR` as a local axiom. For a conjunction `A ∧ B`,
its parts are facts too, shown as derived lines `6a A` and `6b B` ("and-elim"). This also holds for
`case` and for `pick ... with A ∧ B`. Closing the block derives "impl-intro". The last line proved
inside the block becomes `EXPR implies <that>`, on the level above. If the last line derived inside
the block was `false`, closing it *also* derives `not EXPR` by "not-intro", and both formulas are
added. Inside the block, the free variables of `EXPR` are *fixed*. In `assume P $x`, `$x` is one
arbitrary object, the same in every line of the block, so `P $x` follows but not `P $y`. Closing
the block generalizes again, and `P $x implies ...` holds for every `$x`.

A `case` closes like an `assume`, so a sequence of `case`s gives one `EXPR implies <goal>` for every
branch. On the final goal, written out, Kurt looks for a flat `or` fact and one such implication for
every alternative. This works only when the theory contains the general binary schema "or-elim",
and it gives no built-in meaning to an operator that is merely named `or`. A certificate of its own,
`case-elim`, records the rule and the finite list, and the kernel checks both. This works for any
number of alternatives, without making a schematic rule of n premises or searching a Cartesian
product of facts. The disjunction itself must already be derived or stated by `use`, and every
branch must have the same goal. A forgotten branch, disjunction or final claim is the most common
reason why a proof by `case` doesn't finish. It fails with an ordinary "can not derive" on the
final line, not with an error about `case`.

The script `scripts/bench_case.py` measures the running time of `case`. The final step
`case-elim` is cheap and grows about quadratically with the number n of alternatives, to about
50 ms for n = 128. It is always `case-elim`, never a combination that the general search finds. The
blocks are ordinary lines, though. If every block derives the goal with one of n rules that all have
the goal as their conclusion, the search of each block tries all of them, and the whole proof grows
about cubically. It takes about 0.2 s for n = 16, 5 s for n = 64 and 40 s for n = 128 on a slow
machine. For proofs with a handful of cases this doesn't matter. For very many cases, implications
that name their case (`A3 implies G`, stated or proved) are fast, since `case-elim` then uses them
directly, without blocks (0.4 s for n = 128).

### 9.2 `let`

    let SYMBOL             ; or a comma-separated list: let x, y, z
    let CONDITION           ; e.g. let x>0
    let SYMBOL with CONDITION   ; the same, naming the constant, e.g. let x with P(x)
        ...

The keyword `let` introduces one or more new constants. None may already be a declared constant or
be fixed by an `assume` around it. A `$` or `%` name is refused, since the free `$` variables of a
claim need no `let`: they are one arbitrary object in its proof. A condition, as in `let x>0`, also
states the condition as a local axiom, in one step. Closing the block derives "forall-intro". The
last line proved inside is quantified universally over each new constant, in the reverse order of
their declaration, skipping any that turn out to be statement variables. The form `let x with C` is
`let C` with the constant named, and it is refused if `C` is about another symbol.

The keywords `let` and `pick` take their conditions in the same way, but they are opposite rules.
The keyword `let` *assumes* the condition for an arbitrary `x` and gives "for all x"
(∀-introduction). The keyword `pick` needs a known `∃` and gives a witness (∃-elimination). A
`pick` without a matching `∃` says so, and suggests `let`.

### 9.3 `pick`

    pick SYMBOL with FACT
    pick FACT              ; the same, with the SYMBOL that FACT is about, e.g. pick c > 0
        ...

A `pick` requires a known formula `exists $x P` such that putting the new `SYMBOL` in for `$x` in
`P` gives `FACT`. It may also be a formula that follows in one step, which Kurt then shows as a
derived line `13a` before the `pick`. From `P(c)` and a rule `P($x) ⇒ ∃ y (Q y)`, for example,
`pick b with Q(b)` first derives `∃ b (Q b)`. The reason of the `pick` line names the fact it picks
from (``... new constant `b`, by 13a``), and the closing line cites it (`exists-elim(13a)`). If the
fact is found, the `pick` opens a block with `SYMBOL` as a new constant and `FACT` as a local axiom.
Closing the block derives "exists-elim". The last formula proved inside must not mention `SYMBOL`,
nor any other constant introduced on the level of the block, and Kurt checks this. With the check
passed, the formula becomes the result of the block on the level above, without any reference to
the witness.

From an existential with a condition, `exists $x > 0 P($x)` (§4.4), `FACT` is the condition and the
body for the witness: `pick c with c > 0 ∧ P c`. The rule "exists-cond-def" of logic.kurt says that
`∃ (sub $x $v %C) %P` is `∃ $w ((sub $x $w %C) ∧ (sub $v $w %P))`, so no detour through this rule
is needed.

Several witnesses can be picked at once. The line `pick x, y, z with F` is `pick x with ∃ y ∃ z F`,
`pick y with ∃ z F` and `pick z with F`, one inside the other. These are three blocks, but the lines
indent once, and a dedent closes all three. The existential `∃ x ∃ y ∃ z F`, or one step to it, must
be known. The names are distinct, and only the last one carries `with F`. A `break` gives up all
the blocks that the `pick` line opened, since they share one indentation, not only the innermost.

Formulas have the same list. So `∃ x, y, z P` is `∃ x ∃ y ∃ z P`, and `∀ x, y P` is `∀ x ∀ y P`. The
parser writes the binder once for each name, for the binders that are `nested` (§4.4,
proofs/debug/exists-several-variables.kurt). Each name can have its own condition, as in
`∀ x > 0, y > 0 P`, which is `∀ x > 0 ∀ y > 0 P`. A condition after a list of plain names belongs to
one variable, so `∃ x, y > 0 P` is a `ParseError`. It is written `∃ x > 0, y > 0 P` or
`∃ x ∃ y > 0 P`. Only the two quantifiers take a list, not `sum`, `lim` and the like, whose body or
range can't be repeated.

The `SYMBOL` of a `pick` must be a bare name, unlike `let SYMBOL>0` (§9.2). A witness can't carry
a condition of its own as a constant of `let` can. The condition of `let` becomes an assumption that
is quantified away when the block closes. A witness is existential, so an extra condition on it
would be an unproved fact about a specific value, not a sound step. So `pick x>0 with FACT` is
refused with an `EvalError`, and the only property of the witness comes from `FACT`. Without
`with`, as in `pick c > 0`, the whole line is the `FACT`, as `let c > 0` is the condition, and the
witness is the one new symbol it is about.

### 9.4 `sandbox`

    sandbox
        ...
    (closes by dedenting, discarding everything inside -- or by `break`, immediately)

A `sandbox` is a block for trying things out. Everything inside it is discarded and never added to
the theory around it, whether it closes by a dedent (§9) or at once by `break` (§9.5). The end of
the file closes a `sandbox` still open there like a dedent and discards its content
(`sandbox ; 5-7 closed, its content is discarded`).

### 9.5 `break`

    break     ; discard the current block immediately, without proving anything

The keyword `break` closes the current block at once and discards it, without a dedent. No
`impl-intro`, `forall-intro` or other rule applies, and nothing is added anywhere. It works in the
same way in a file and in the shell, on any open block, and gives up the innermost open thing.
Breaking out of a `proof` gives up only this attempt. The `show` it was trying to prove stays open,
and a new `proof` can follow. Right after a `show`, or after the `break` of its `proof`, no block is
open for the claim, so `break` withdraws the claim itself. So `break`, `break` gives up a proof
completely. A withdrawn claim is still to do. The file ends with "Proof almost checked" and the
claim among its `todo`s, and it is not complete for `--json` and the grader. A claim that is
neither proved nor withdrawn is an error at the end of the file ("has no proof").

A `break` can't close the level that a file starts in (§8.2, §9). No block written by the user is
there to close, so `break` raises an error and leaves the level as it is.

### 9.6 `expect`

    expect "KIND"
        ...
    expect "KIND" "TEXT"
        ...

The keyword `expect` opens a block whose content is *expected to raise* an error of the kind
`KIND`, and with `TEXT`, an error whose message contains `TEXT`. Each kind belongs to one stage of
reading and checking a line:

| kind | when |
|---|---|
| `ScanError` | a symbol can't be scanned (an unknown character, a number with too many digits) |
| `ParseError` | the line can't be read: brackets, indentation, a chain's continuation, an incomplete expression |
| `EvalError` | the line is readable, but the statement isn't allowed: wrong arguments of a keyword, conflicting declarations, `load` problems, a claim that isn't a statement |
| `TypeError` | sorts, the arguments of `sub`, the variable or condition of a binder |
| `ProofError` | a claim can't be derived, a block can't close as it should |

The library gives each error its kind as `.kind` (`KurtException.KNOWN_KINDS` lists them). If
something inside the block raises this kind, the whole block, with anything it did, is discarded,
and the check goes on with the next statement, as when `break` discards a `sandbox`. If the block
closes normally without an error, that itself is the failure
(`` ExpectationError: this `expect "KIND"` block finished without raising a `KIND` ``). An error of
the *wrong* kind is a failure too, reported with both kinds.

So a proof file, or a lesson such as `keywords/16-expect.kurt`, can show a mistake and have Kurt
confirm that it still fails in the expected way. A comment that nobody checks again can't do this,
and neither can a separate test that matches the exact text of an error, which breaks easily.

The expected error may come from anywhere inside the block. It may come from a statement directly
inside it, from inside a nested block (`assume`, `proof`, another `expect`, ...), or while such a
nested block closes, by a failing `qed` or by the dedent that closes a `let`, `pick` or `proof`. In
the last case, the line that caused the dedent is already outside the `expect` block, so it is still
evaluated afterwards. The lines of the block after the one that raised the error are skipped. Since
the content of an `expect` block is always discarded, `use` is allowed inside it (§6.2). A second
string is a text that the message of the error must contain, as in
`expect "ProofError" "can not derive"`, and a string can't contain `"`. A `break` inside `expect`
closes the `expect` block itself. Some errors only a whole file can make, such as a proof still
unfinished at its end, a `show` without a proof or `break` at its top level. These are checked by an
`expect` around a `load` of such a file (`tests/how-to-write-test-proofs.md`).

## 10. Session toggles and output

    format sexpr | normal | source     ; stored tree, readable normal form, or source spelling
    hint on | off                  ; in the shell: before each prompt, what could come next
    calc on             ; from here to the end of the file, a step may follow by computing with numbers
                        ; (the symbols bound with `builtin`) -- once, at the top level, see below

Each of these, called without an argument, reports its current setting instead of changing it, and
`format` also names the other options.

The default `format normal` is the readable form. The line is echoed as written, and the facts it
prints later show its stored form. The form `format sexpr` shows the expression tree as it is
stored. The form `format source` shows the spelling of the input that is saved with a stored
formula, with its aliases, brackets and order of operands. An expression that Kurt made itself, with
no spelling of its own, is shown in the normal form. Editors that need positions use the structured
data of the library or the language server, not a parse of the display.

#### What `calc` computes

What `calc` computes is said by the theories. They bind their symbols to the calculator of Kurt,
whose operations are `add`, `subtract`, `negate`, `multiply`, `divide` and `power`, `transpose` and
`determinant` for matrices (below), and the comparisons `eq`, `ne`, `lt`, `le`, `gt` and `ge`. The
theory number.kurt says:

    builtin _+_ add, _-_ subtract, -_ negate, _*_ multiply, _/_ divide, _^_ power
    builtin _=_ eq, _<_ lt, _<=_ le

The symbols `>`, `>=` and `≠` are read as `<`, `<=` and `¬(… = …)` (`inline`, §6.2), and the
negation of a computed comparison, such as `¬(2 = 3)`, holds by calc. A symbol that isn't bound is
never computed. The calculator checks steps, not axioms. It does not refuse `use 2 = 3`, but it
contradicts it (§6.2). It also computes with sets of numbers. The calculator knows `naturals`,
`integers` and `rationals`. The theory natural.kurt says `builtin Nat naturals`, number.kurt does the
same for `Int` and `Rat`, and set.kurt says `builtin _in_ element`. Then `calc on` proves `3 ∈ Nat`
and `-3 ∈ Int`, but not `-3 ∈ Nat`. The theory complex.kurt binds `i` to `imaginary`. An expression
of numbers, `i` and the operations is then computed exactly, with rational real and imaginary parts.
So `calc on` proves `(1 + 2 * i) * (3 - i) = 5 + 5 * i`, `i * i = -1`, `(1 + i) ^ 2 = 2 * i`, with a
power whose exponent is a natural number up to 64, and `i ≠ 0`.

#### `builtin`

The declaration `builtin` gives a symbol a meaning that Kurt itself implements. This is an operation
of the calculator, as above, or a *role* in the search. Kurt gives no symbol a meaning by its name
alone, only by the roles that the theories assign:

| role | in | what the engine does with it |
|---|---|---|
| `equivalence` | propositional.kurt: `builtin _iff_ equivalence` | a fact `A iff B` is used as `A implies B` and as `B implies A`; `def` may define with it |
| `disjunction` | propositional.kurt: `builtin _or_ disjunction` | `case` blocks for the alternatives of a fact `A or B or ...` close by "case-elim" (with propositional's "or-elim") |
| `negation`, `falsum` | propositional.kurt: `builtin not_ negation, false falsum` | an `assume A` block whose last line is `false` also gives `not A` ("not-intro") |
| `equality` | equality.kurt: `builtin _=_ equality` | `def` may define with it |
| `universal`, `existential` | logic.kurt: `builtin forall universal, exists existential` | the outer `∀`s of a fact are stripped (its variables stand for anything), `let` closes with the universal ("forall-intro"), `pick` opens from the existential ("exists-elim"); they need a binder with two arguments |
| `setbrackets`, `setbuilder`, `emptyset` | set.kurt: `builtin { } setbrackets, {_\|_} setbuilder`, `builtin emptyset emptyset` (`∅`) | sets by their elements and by a property: see below |
| `description` | logic.kurt: `builtin the description` | `the x P(x)` has the sort of its variable `x` (§4.4), in the type check and the kernel; it needs a binder with two arguments and `prop the 2` |

A role needs the matching `prop` signature (`prop _iff_ 0 1 2`), and a role has one symbol. Only a
trusted theory, one that comes with Kurt or one from a `-p` directory, can assign a role, since a
role changes what Kurt derives. A file can bind an operation of the calculator, like an axiom, but
not with `--strict`. So the own `iff` or `or` of a file, without propositional.kurt, is just a
relation.

#### Sets

With the roles of sets of set.kurt, braces make three kinds of terms. The term `{a, b, c}` is a set
by its elements (`({} a b c)`), `{x ∈ A | P}` is a set by a property (the set builder, a term of the
shape `{_|_}`), and `{}` is `∅`. So a rule about `{$y}`, like "singleton" of set.kurt
(`$x ∈ {$y} ≡ $x = $y`), never reads a set builder or a list as its one element
(proofs/soundness/sets-by-their-elements.kurt). The term `{(a, b)}` is the set with one element, the
pair. For each set by its elements in a line, Kurt adds the rules for it to the file, from the
source `<set enumeration>`, and the kernel checks them like any rule. Each element is an element, so
`c ∈ {a, b, c, d}` holds in one step ("element-3-of-4"). Membership is the disjunction,
`$x ∈ {a, b, c} ≡ $x = a ∨ $x = b ∨ $x = c` ("enumeration"), which `case` splits. For a set of
constants of the file this rule is about the set itself, and otherwise about its length
("enumeration-n"). The order of the elements counts for the terms, and `{a, b} = {b, a}` follows
from "extensionality". About 15 elements take a second or two, and a disjunction of twenty or more
is slow to find.

With interval.kurt, `...` lists numbers. The set `{a, ..., c}` goes in steps of one ("range"), and
`{a, b, ..., c}` and `{a, b, ...}` go in steps of `b - a`, for `a < b` ("progression",
"progression-intro", "progression-infinite", ...). Each membership is an `∃ k ∈ Nat`
(proofs/natural-numbers/progressions.kurt). One or two elements fix the step. More elements, as in
`{2, 3, 5, 7, 11, ...}`, would only suggest a pattern, which Kurt can't know, so it refuses them. A
set builder says it, as in `{p ∈ Nat | prime p}`.

The set builder is one construct with three parts: the variable `x`, the set `A` it ranges over and
the statement `F`. It is "the set of the `x` in `A` with `F`". Kurt writes it with one shape,
`{_|_}`, a mixfix binder with two holes. It reads it as one term with two arguments, the binding
condition `x ∈ A`, with the variable and its set together as in `∀ x ∈ A F`, and the body `F`. The
shape is read with the braces `{_}` and `{}`. After `{`, a `}` ends `{}`, and anything else starts a
hole, which `}` ends (`{a, b}`) or `|` ends (the set builder). The next fixed token of a shape ends a
hole only at its own depth. Inside round brackets, or in the last hole, `|` is whatever else it is,
such as the divisibility of divisibility.kurt (`alias | divides`). So `{n ∈ Nat | n | 12}` is the
set of the divisors of 12, and divisibility in the first hole needs brackets, as in `{(a | b), c}`.
The variable is bound as by any binder (§4.4), the body is a statement (§5.1), and `x` ranges over
the elements of `A`. Without a set, `{x | F}` can be written, but set.kurt has no rule for it, since
comprehension without a set would allow Russell's paradox. The rule "separation" of set.kurt only
carves a part out of a given set. The file proofs/paradoxes/russell.kurt assumes the unrestricted
rule as an axiom of its own and derives `false`.

#### Vectors and matrices

With matrix.kurt (`load matrix`), a pair of brackets bound to `matrixbrackets` makes literals of
numbers (`builtin [ ] matrixbrackets`, with both brackets of the pair declared by `notation [_]`).
Such a pair takes no other role. The literal `[1, 2, 3]` is a row, `[[1, 2, 3], [4, 5, 6]]` is a
2x3 matrix row by row, and `[[1], [3], [5]]` is a column. A row `[1, 2, 3]` and the matrix
`[[1, 2, 3]]` with one row are the same value. The operations `add`, `subtract`, `negate`,
`multiply` (a number times a matrix, or a matrix times a matrix), `transpose` and `determinant` and
the comparisons `eq` and `ne` compute them exactly, and `/` divides numbers only. Shapes that don't
fit give no value. Written over several lines, each line inside the brackets is a row, as on paper:

    A = [1, 2, 3
         4, 5, 6]          ; is [[1, 2, 3], [4, 5, 6]]

A line break inside a pair of brackets bound to `matrixbrackets`, without another such pair in
between, ends a row. Elsewhere it is a space, also inside a `[ ]` that isn't bound, so it is the
theory that makes the brackets special, not Kurt. In the normal output on the screen, a matrix with
two or more rows is printed on aligned lines, and row vectors stay compact:

    [[  1, 20],
     [300,  4]]

This is only for display. Saved `.kurt` source keeps the accepted input lines, `format sexpr` keeps
the structure on one line, and `format source` shows the spelling of the input of a stored formula.
The theory matrix.kurt has its own `+`, `-` and `·`, so it isn't loaded together with number.kurt
(§8.2). It computes with literals and has no laws for matrices written with variables. For those,
proofs/mafi1/matrices.kurt works over a field. As everywhere with `calc on`, a name defined as a
matrix (`def A = ...`) isn't computed in the same line. It is replaced first, one step per line.

#### Numbers

A binding is like an axiom (`1 + 1 = 2`, `2 + 1 = 3`, ...), so `--strict` refuses it outside the
trusted theories, and the symbols of a trusted theory can't be bound anew. Symbols bound to
operations of the calculator are constants. The binding gives them a fixed meaning and reports
`const SYMBOL ; added constant` if this role was not known yet. A variable or a binding operator
can't also be bound to the calculator. Numbers are exact. They are integers, decimals and fractions.
The decimal `0.1` is one tenth, so `0.1 + 0.2 = 0.3` holds, and fractions stay fractions
(`1 / 3 + 1 / 3` is `2 / 3`). What has no exact value isn't computed: `1 / 0`, `0 ^ -1`, `2 ^ 0.5`
and `0 ^ 0`, which number.kurt leaves open. Neither is a result with more than 1000 digits, and a
longer literal of a number is a `ScanError`. The terms `0 + x` and `1 * x` are `x`, and `0 * x` is
`0`. In number.kurt, `^` is right-associative and binds more tightly than the prefix `-`. So
`- 2 ^ 2` is `- 4`, and `2 ^ 3 ^ 2` is `2 ^ 9`. A decimal with an integer value is that integer, so
`1.0` is `1`.

#### A step by computing

With `calc on`, a line may follow by computing. The line is not changed but stored as written. It
follows if its computed form follows, as `1 + 1 = 2` is computed to `2 = 2`, by calc. The search
uses the computed forms of the facts written with `calc on`. If this fails, the line is searched as
written. So `(1 + n) * (1 + n) = 1 * (1 + n) + n * (1 + n)` is an instance of "distrib-add", and
`∃ k (7 = 1 + k)` follows from `7 = 1 + 6`. Kurt does no symbolic simplification. A comparison of
numbers, such as `3 <= 4` or `2 + 2 < 5`, is proved directly "by calc". A claim follows "by calc"
from a fact that computes to the same thing, as `x = -25` from `x = (-5) * 5`. A line that is a fact
as written is cited as that fact, `by 11b`, not `by calc(11b)`.

Results of substitutions (`sub`, as in `induction` or `equal-elim`) are computed too. Putting `k + 1`
into `$x + 1` gives `k + 2`, not `k + 1 + 1`. While a rule is matched, a part of it is computed as
soon as its variables have values. With `$n := 3`, the `($n - 1)!` of "factorial-step" matches `2!`,
and after `def f($x) = $x * $x`, `f(3) = 9` follows in one step. A condition of a rule whose
variables the claim fixed is computed if no fact gives it. With `$m > 0 ⇒ A($m, 0) = A($m - 1, 1)`,
the line `A(1, 0) = A(0, 1)` follows "by A-succ-zero(calc)", without a line `1 > 0`. A condition with
a variable that the claim leaves open is not computed.

But `calc` doesn't *solve*. The `$b / $c` of "gt-div-pos" doesn't match `0` while `$b` is still
unknown. Such steps are stated as lines of their own, or a rule that fits is used, like "div-pos".
Nor does `calc` combine a rewrite with a calculation. The line `x = 6` doesn't follow in one step
from `x = 2 * y` and `y = 3`. With `x = 2 * 3` in between, `x = 6` follows by calc. Solving for an
unknown while matching, or several steps at once, would not fit the idea that each line is one step
that a reader can check (§6.1). The line in between is the step.

#### `calc on` is like a `use`

A step by calc rests on more than the axioms of the theories, since number.kurt alone does not
derive `123 * 456 = 56088`. So `calc on` acts as a `use` of every true equation and comparison of
numerals, and of the memberships that the calculator decides, such as `3 ∈ Nat`. It is written like
a declaration of the file, as `load` is: at the top level, once, holding from its line to the end of
the file, in the blocks too. It is not exported, so a file that loads one with `calc on` gets its
theorems, not the calculator. There is no `calc off`, since it would take back axioms that earlier
lines may have used. A file that should not compute, such as an exercise that asks for the steps,
does not say `calc on`.

#### Why `calc` is sound

This holds also for the files that load one with `calc on`. Every fact that the calculator gives is
true in the numbers that the theories describe, since it computes exactly, with integers and
fractions. So are the axioms of the theories, which `kurt --lean` proves in Mathlib. So there is one
model in which every axiom, every fact by calc and every theorem holds, and no file can derive a
contradiction from them, unless it adds false axioms of its own. In particular, a file F that loads
a theory T whose theorem `A` was proved by calc can't derive `not A`. The facts of F are the axioms
and theorems of T and its own `use`s, so `not A` would follow in T as well, and T, with `A` by calc,
would already be inconsistent.

This rests on two things. The trusted theories bind the symbols to the calculator, and `builtin` is
refused in a file that isn't trusted. And the calculator agrees with their axioms. It leaves
`0 ^ 0` open, as number.kurt does, and the exponent laws of number.kurt are for a positive base,
where they agree with the calculator (doc/kurt-soundness.md §8.16). The option `kurt --foundation`
lists the steps by calc that a result rests on. The option `kurt --lean` proves them with `norm_num`
and other tactics in turn, and a step that none of them proves is a `sorry`, which Lean reports.

#### Help in the shell

With `hint on`, the shell prints before each prompt what could come next
(`; hint: next, e.g. proof`). This is `proof` after a `show`, in a proof its goal and then `qed`, in
a chain its relation, and in a `case` block the other alternatives. Tab on an empty line writes it.

A line `breakpoint` in a proof file stops the check there, at a terminal or with `kurt -i FILE`.
The shell then goes on with this state: the open blocks, the facts and what is still to prove. Steps
can be tried there, and the one that works is written into the file. Ctrl-D ends the shell. Without
a terminal, as in the playground or Kurt from Python, it shows the state, and the check goes on. In
a file that another one loads, it is skipped. After an error, `kurt -i FILE` also goes on in the
shell at the failing line, with the state there (`keywords/45-breakpoint.kurt`).

Tab in the shell, at a terminal, completes. On an empty line it gives the next step, as `hint`
does. After `=` with `calc on` it gives the value, so `17*42=` and Tab gives `17*42=714`. It turns a
LaTeX shortcut into its symbol, so `\forall` and Tab gives `∀`. After `load` it gives a theory or a
`.kurt` file in the directory, and otherwise keywords, symbols and labels (`"and-` gives
`"and-elim"`). With several possibilities, Tab writes what they have in common, and a second Tab
lists them. It only writes text, and every line is checked as usual. The command `help` prints the
description of every keyword in one line each, and `help use` the one of `use`.

## 11. Known gaps (so you don't mistake them for bugs in your proof)

Some things that look like bugs in a proof are how Kurt works. Three come up most often:

- *A derivation is one step* (§6.1). Several facts `A implies B` are chained by hand, one derived
  line at a time. Two facts with operators of the same declared `chain` (§4.6) combine in one step
  (`$a < $b` and `$b < $c` give `$a < $c`, also for chains of `implies` and `iff`). This is still one
  combination, not chaining of any length.
- *"and-elim" needs `load propositional`*, or an instance stated as an axiom. It is not built in, as
  "and-intro" is (§8.1).
- *A pair of `brackets` of your own does not disappear* as `(` `)` does. It stays an operator,
  printed as `[]` or `{}` in the form of s-expressions (§4.2).

The subsections below list what is not implemented, and why Kurt has no namespaces. Each entry says
what a proof does instead.

### 11.1 Not implemented, maybe never

These features were considered and left out, at least until after 1.0, some of them on purpose:

- *`calc` that solves* (§10): matching `$b / 3` against `0` while `$b` is still unknown, or a
  rewrite and a calculation in one step (`x = 6` from `x = 2 * y` and `y = 3`). This is left out on
  purpose, since each line is one step that a reader can check. The step in between is written
  (`x = 2 * 3`, then `x = 6`).
- *`def` by pattern matching on constructors*: `constructors Nat 0, s`, saying that `Nat` is built
  freely from `0` and `s` (every element is `0` or `s n`, `s n ≠ 0`, `s` injective), then
  `def fact 0 = 1` and `def fact (s $n) = (s $n) * fact $n`. This would be a recursive definition
  that is a definition, not an axiom. The patterns would have to be constructors only and not
  overlap, and the recursion would have to be structural, since otherwise
  `def f (s $n) = f (s $n) + 1` gives `0 = 1`. And `constructors` is itself a claim about `Nat`, to
  be proved or allowed only in trusted theories. Until then, recursive definitions are axioms of
  `use` with a label, like "factorial-step" in number.kurt.
- *A normalizer for ring expressions*, like `ring` of Lean: a line "by ring" that holds if both sides
  are equal as polynomials, such as the computations `ad - bc` of 2×2 determinants in one line. It
  would need a declaration of which operators form a commutative ring and a large piece of trusted
  code, and a reader couldn't check such a line by one rule, for the same reason as for `calc` that
  solves. Instead, each rearrangement is a line, with the laws of the theory, as in proofs/mafi1/.
  Missing laws, like `$a - ($b - $c) = $a - $b + $c`, belong in the theory.
- *`calc` that unfolds a recursive function of a file*: printing the value of `fact(3)`, say, by
  applying the axioms of the function ("factorial-base", "factorial-step" in number.kurt) until none
  applies, beyond the few operations of arithmetic that `calc on` computes. This is left out on
  purpose. The operations of the calculator are implemented in Kurt, trusted and known to
  terminate. The recursive axioms of a file have no check of termination or confluence, so a loop
  that reduces until done could run forever on a recursion that is badly stated. A printed answer
  instead of a checked proof would also break the rule that every claim gets a reason that the
  kernel can check (doc/kurt-soundness.md). The unfolding is written as a chain, one step at a time.
- *Sort parameters*, which Kurt doesn't have: a structure over a carrier of a sort of its own, such as
  the integers as a group, `group(Int, _+_, 0, -_)`. The rules of group.kurt are over all objects
  (`$a ∈ $G`), and `+` takes numbers, so the instance doesn't fit the sorts. The operator could bring
  the sort along, with polymorphic elements `$$a` and the sort of the use fixed by `+`. But
  group.kurt is full of `$a ∈ $G`, and a polymorphic variable may not stand there, since
  extensionality over the numbers alone would give `∅ = {∅}`. Its definitions would have to be
  families, one per sort, which needs sort parameters for `def`s and rules, with a soundness
  argument of their own. A file about the integers as a group states the facts of groups it needs
  for `+` itself.
- *Two substitutions in one formula*, which are not wanted: `sub $x $T (sub $y $N M)` is refused,
  and so is a `sub` in a goal. The search finds the value and the hole of a `sub` from the goal, for
  one hole, and two holes would make the matching higher-order unification. Only the lemma that the
  substitutions commute needs it, for an older strategy of proof. Preservation and Church-Rosser by
  parallel reduction need one `sub` per step (doc/kurt-current-limits.md §2.3).
- *A rule with a hypothetical premise for a binder of Kurt*, which is not wanted. The rule of typing
  of a *named* `λ`, `has (extendx Γ x A) M B ⇒ has Γ (λ x M) (fun A B)`, is accepted but can't be
  used. The `x` is the binder of `λ x M` and an ordinary argument in the premise. When the binder
  matches the name in the goal, the other occurrence keeps the name of the rule. Making it work would
  let the bound name of the goal leave its binder and stand free in the premise. This is the area
  of capture and eigenvariables, where soundness is most delicate, and it would need a condition of
  freshness that Kurt can't state. The de Bruijn form of lambda.kurt has the general rule without
  this problem.
- *A second symbol of quantification for `let`*, which is not wanted. The keyword `let` closes a
  block with the one universal quantifier, and `pick` opens one from the one existential. The sort
  of a binder already tells the ranges apart (`∀ X` over sets, `∀ n` over numbers, second order as
  `let X ∈ ℘(Obj)`). A second symbol would be a second spelling, and choosing between them by sort
  would enter the rules of blocks in the kernel. A different display is a matter of notation
  (`tex`, `inline`).

Each of these would make a line harder to check by one rule, or need a part of the soundness
argument that Kurt doesn't have. The alternative named in each entry gives the same proof with
lines that the kernel checks.

### 11.2 Why no namespaces

Two theories that declare symbols with the same name can't clash in the way `import` does in most
languages, since a symbol is declared by one file only (§8.2). The line `load number, field` can't
make both declare `+`. Where a namespace would seem to be needed, as for the operation of a group,
`+` in one group and `·` in another, `group.kurt` uses an *operator variable* instead. Its theorems
are stated over an operator variable `⋆` (`var star`, `notation _star_`, alias `⋆`), which is
instantiated with an operator given as an argument (`group(R, _+_, 0, -_)`, `tutorial/24`), not by a
qualified name. The theories `field.kurt` and `vectorspace.kurt` still declare their own `+`, so they
are not loaded together with number.kurt. Which `+` is meant is something you pass in, not something
you look up.

Besides the theories that declare their own `+` (number.kurt, field.kurt, matrix.kurt, §8.2) and
`modal.kurt`, whose constructors of formulas `∧`, `∨` and `¬` clash with those of propositional.kurt
(§8.2), the clash among the theories of Kurt is `⊢`. The "A is a theorem" of `modal.kurt` and the
judgment of typing `Γ ⊢ M : A` of `lambda.kurt` are unrelated notations that share the glyph `⊢`,
both in the shape `_⊢_`. This matters only if one file loads both. A token shared by different
shapes is no clash, as with the `_:_` of lambda.kurt and the `_:_→_` of set.kurt (§8.2). A general
namespace scoped by blocks would seem to fix this: open a block, use the notation of a theory inside
it, close it, and the notation is gone. Kurt has the levels for it. A declaration (`infix`, `binder`,
`arity`, ...) is visible only from the level that made it and the levels inside it, since a lookup
goes up through the levels, never sideways or down.

But this is harder than it looks. When a block closes and one of its formulas reaches the level
above (the "impl-intro" of `assume`, the "forall-intro" of `let`, ...), any notation that the
formula needs travels with it. The declaration moves to the level above, as the exported facts of a
`load` carry the notation they need (§8.2), since otherwise the formula couldn't be printed or
parsed again. So the declaration is no longer scoped to the block once *anything* that uses it
leaves the block. Kurt tracks every symbol used in a formula, along the levels as the lookups do,
and refuses for good to declare it differently anywhere reachable from that point
(`EvalError: symbol \`...\` has been already used in a formula, declaring it now would change what that formula means`).
This is on purpose, since changing what an existing fact means without a word would be unsound.
So opening a namespace, using a clashing notation, closing it and using the symbol differently later
does not work if anything inside the block remains. The two meanings would have to be two different
symbols inside Kurt, not two scopes of the same one.

A declaration of grammar inside an `assume`, `case`, `let`, `pick` or `proof` would not be scoped to
the block, for the reason above, so it is refused there (§4.1, §6.2), as `use`, `load`, `chain` and
`inline` are. A `def` is allowed in a block, since its symbol is a constant of the block, gone when
the block closes, and no result may mention it, so nothing of it leaves the block (§6.2). The
declarations `infix`, `prefix`, `postfix`, `brackets`, `arity`, `binder`, `nested`, `flat`, `sym`,
`alias`, `sort` and `default` stand at the top level, or inside a `sandbox` or `expect`, whose
content is discarded anyway.
