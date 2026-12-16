# Kurt

[![CI](https://github.com/harmeling/kurt-lang/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/harmeling/kurt-lang/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/kurt-lang)](https://pypi.org/project/kurt-lang/)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue)](https://pypi.org/project/kurt-lang/)
[![arXiv:2612.20362](https://img.shields.io/badge/arXiv-2612.20362-b31b1b)](https://arxiv.org/abs/2612.20362)
[![Try it in the playground](https://img.shields.io/badge/try_it-playground-2ebe6e)](https://www.kurt-lang.org)

<img src="https://raw.githubusercontent.com/harmeling/kurt-syntax/main/images/logo.svg" alt="the logo of Kurt: ⊢kurt" width="96" align="right">

Kurt is a proof language in which a proof is readable, structured and automatically checked. Each
line states one claim. Blocks for assumptions, cases, arbitrary objects and witnesses are indented,
so the structure of the argument is visible on the page. Kurt checks every line and says why it
holds, or which premise is missing. You don't write the reasons and need no tactics: Kurt finds
the rules in the theories the proof loads.

The paper [arXiv:2612.20362](https://arxiv.org/abs/2612.20362) introduces the language and its
design. When you use Kurt in your work, please [cite the paper](#how-to-cite).

To have an AI agent explain Kurt to you, give it this prompt:

```
Read https://raw.githubusercontent.com/harmeling/kurt-lang/main/README.md
and explain Kurt to me. If you need details, read
https://raw.githubusercontent.com/harmeling/kurt-lang/main/doc/kurt-ref.md
```

As machines get better at finding proofs, it matters more that people can read and understand
them, one step at a time. Kurt is made for this reader, whether the proof comes from a person or a
machine. Whoever writes proofs, or learns to write them, gets the feedback that tests give to
programmers: on each line, within seconds. Kurt has been developed by Stefan Harmeling (TU
Dortmund) since 2016.

Kurt 0.14 is a public beta. The language isn't frozen yet, so a proof written for 0.14 may need
small changes for 1.0. The file `CHANGELOG.md` marks each such change as "breaking". In 0.14, for
example, operators are declared with `notation _+_ 60 60`, and the value `f(a)` of a mapping has no
sort of its own.

The playground at [www.kurt-lang.org](https://www.kurt-lang.org) runs the same Kurt in the browser,
without installing anything. Its menus have the tutorial, the keyword lessons, the exercises, the
proofs of the paper and the proofs of a lecture on linear algebra (mafi1). A link can open one of
these files, for example
[`www.kurt-lang.org/#file=exercises/01-knights-and-knaves/2-two-islanders.kurt`](https://www.kurt-lang.org/#file=exercises/01-knights-and-knaves/2-two-islanders.kurt).
A whole proof can be a link too. The playground's Share button makes one, and on the command line
`kurt --share proof.kurt` prints the link of a file. The command `kurt --unshare LINK > proof.kurt`
turns a link back into a file. Section 1 of the reference describes both kinds of links.

The reference describes the whole language in one place: [`doc/kurt-ref.md`](doc/kurt-ref.md). It
is also a website with a search and a page per section,
[www.kurt-lang.org/reference](https://www.kurt-lang.org/reference/).

## A first proof

A file `modus-ponens.kurt`:

    ; simple modus ponens proof
    prop A, B
    use A implies B
    use A
    B

Check it on the command line:

    $ kurt modus-ponens.kurt
    This is Kurt, v0.14.1 (made by Stefan Harmeling, 2016-2026), 14764e12cfc6 (SHA-256 of kurt.py)
       2  prop A                                    ; statement places declared
       2  prop B                                    ; statement places declared
          const A                                   ; added constant
          const B                                   ; added constant
       3  use A implies B                           ; without proof
       4  use A                                     ; without proof
       5  B                                         ; by 3(4)
    Proof checked

Each line gets the reason it holds. Here `B` follows by the rule of line 3 from the fact of line 4.
The next proof has blocks. It loads the theory `propositional`, which comes with Kurt:

    ; if A implies B, then not B implies not A
    load propositional
    prop A, B

    show (A implies B) implies (not B implies not A)
    proof
        assume A implies B
            assume not B
                assume A
                    B
                    false
                not A
    qed

Called without a file, `kurt` starts an interactive shell. The shell reads the same language
with the same indentation rules as a file.

## What Kurt offers

- *Proofs as text.* A proof is written line by line. Kurt finds each step by itself, from the facts
  and rules in scope. You need no tactics or rule names.
- *Theories written in Kurt.* The standard theories cover propositional and first-order logic,
  equality, sets, arithmetic, natural numbers with induction, divisibility, finite sets, complex
  numbers, analysis (sums, limits, derivatives, integrals), groups, fields, vector spaces, matrices,
  the lambda calculus and the modal logic T. Even the grammar is declared in these files (`notation`,
  `binder`, `chain`), so a reader can look up what each step rests on.
- *A kernel that checks every step again.* The search hands each accepted step to a small checker as
  a certificate. The command `cert N` shows the certificate of line `N`. Kurt keeps the certificates
  of a checked file in a `.kurtc` file, and the next run checks them again without any search.
- *Exact arithmetic.* With `calc on`, the claim `0.1 + 0.2 = 0.3` holds and `1 / 3` stays a fraction.
- *Strict checking.* The option `kurt --strict` rejects axioms (`use`), `todo` and new rules outside
  the theories that come with Kurt. A grader can rely on it.
- *Documents and other formats.* The options `--latex` and `--markdown` write the checked proof with
  its reasons in mathematical notation. The option `--lean` writes a Lean 4 file that Lean checks,
  with Mathlib for the numbers. What isn't translated yet becomes a `sorry` there. The option
  `--annotate` writes a copy of the file with each line's reason as a comment, which Kurt checks
  again.
- *What a proof rests on.* The option `--foundation` shows the axioms, definitions and `todo`s
  that each theorem rests on. The option `--unused` names the lines of a proof that nothing cites.
- *No dependencies.* Kurt is one Python file. A single self-contained script with all theories
  embedded is part of every release.

The options `--latex`, `--markdown`, `--lean` and `--annotate` write the new file next to the proof.
With `-o OUT` they write it elsewhere, and with `-o -` to the standard output. Section 1 of the
reference lists all options of the command line.

## Installing

With Python 3.10 or newer, from [PyPI](https://pypi.org/project/kurt-lang/):

    pip install kurt-lang

Then run `kurt` or `python -m kurt`. Between releases, the command
`pip install git+https://github.com/harmeling/kurt-lang.git` installs the newest state of the
repository.

With [uv](https://docs.astral.sh/uv/), to get the `kurt` command on your PATH without touching
any project environment:

    uv tool install kurt-lang

Kurt also runs without installing. Download the single self-contained `kurt.py` of the latest
release:

    https://github.com/harmeling/kurt-lang/releases/latest/download/kurt.py

The file has all the theories embedded, so `load propositional` works right away. It needs
nothing but Python: `python3 kurt.py proof.kurt`. The script `scripts/build_standalone.py` builds
the same file from this repository into `dist/kurt.py`. To keep the theories as separate files
that you can edit, copy `src/kurt/kurt.py` together with the directory `src/kurt/theories/`.

Kurt can also be called from Python, for example by a grader or an editor:

    import kurt
    result = kurt.check_text('load propositional\nprop A, B\nuse A implies B\nuse A\nB\n')
    result.ok, result.complete, result.error, result.output     # complete: also no `todo` left
    result.events      # each line: its id, kind, rule, the lines it uses (also `kurt --json FILE`)

    session = kurt.new_session(kurt.RunConfig(strict=True, paths=('teacher/',), time_limit=30))
    session.check_file('proof.kurt')        # time_limit: seconds of search per line (`kurt --budget 30`), else a `ResourceError`

Each session has its own options and state: fresh names, certificates and the cache of checked
theories. So checks in one process don't influence each other. A process runs one check at a
time. For checks in parallel, use several processes.

## Documentation

- [`tutorial/`](tutorial/) is the tutorial, 31 lessons (00 to 30), with 09a and 29a besides. It goes task
  by task: prove an implication, argue by contradiction, split into cases, rewrite with equality,
  use induction, understand the message "can not derive". Each lesson is a Kurt file you can run
  and change.
- [`keywords/`](keywords/) has 52 short lessons (00 to 51). Each explains one keyword or core
  symbol ([plan](keywords/plan.md)).
- [`exercises/`](exercises/) has exercises by topic: logic puzzles, quantifiers, sets, functions,
  relations, groups, induction, limits and calculus. Each exercise loads the scene of its topic and
  leaves the proofs to do. The script `scripts/grade_exercise.py` grades a solution.
- [`doc/kurt-ref.md`](doc/kurt-ref.md) is the language reference. It is also a website with a search
  and a page per section, <https://www.kurt-lang.org/reference/>, next to the playground.
- [`doc/kurt-spec.md`](doc/kurt-spec.md) specifies the logic: variables, the step relation, the
  rules of the blocks, definitions, files, trust and the kernel.
- [`doc/kurt-soundness.md`](doc/kurt-soundness.md) says what the checker's correctness rests on,
  rule by rule. It lists the bugs found so far, each with its regression test.
- [`doc/kurt-kernel.md`](doc/kurt-kernel.md) describes the kernel step by step: what it checks of each
  step. [`doc/kurt-kernel-code.md`](doc/kurt-kernel-code.md) reads the same kernel as code. Each of
  its chunks is cited from `kurt.py`, and a test keeps the chunks equal to the code.
- [`proofs/`](proofs/) has many more example proofs. Each one is also a test.

The website of the reference is built from `doc/kurt-ref.md` by the script
`scripts/build_reference_site.py`. It follows the main branch of this repository, so it changes
the day after the file does.

## Why trust it?

A checker is only useful if what it accepts is correct. In Kurt, the kernel checks again every
step that the search finds. Each loaded theory is checked on its own, independent of what was
loaded before. A `def` must be conservative. Adversarial test files in `proofs/soundness/` keep
every bug found so far from coming back. Three more checks run beyond the tests. The first runs
the search against the kernel on every proof file with random sort declarations. The second is a
semantic oracle that tests the accepted steps in random order-sorted models. The third exports
whole proofs to Lean, where Mathlib proves all but one of the axioms of the standard theories.
Kurt's kernel still shares the parser and the normal forms of terms with the search, unlike the
small kernels of Metamath or HOL Light. The file `doc/kurt-soundness.md` says what is trusted.

## Proofs people can read

A checker says that a proof is correct. A readable proof also lets someone follow it. In Kurt, a
proof has one claim per line, each with the reason Kurt found for it. Kurt is a small checker. It
has neither the libraries nor the reach of Lean, Isabelle or Coq. Ten open problems, from Zorn's
lemma to algebraic geometry, show what Kurt can do today and what is still missing. Each has a
discussion, listed in [the discussion of the open problems](https://github.com/harmeling/kurt-lang/discussions/12).
Progress, partial results and failed attempts are welcome there.

## AI assistance

Stefan Harmeling has developed Kurt since 2016, up to a working checker with the proof blocks,
the search and some of the theory files. Since September 2026, AI coding agents have extended it
together with him. They added the kernel, the sorts and the editor support, among other things.
These AI tools were used:

- *ChatGPT*, in interactive chat, to find bugs and to work out details of the search procedure, in
  particular how to generate all possible matches.
- *AI coding assistants* since September 2026: Anthropic's Claude via Claude Code, and OpenAI's
  Codex. They implemented features and wrote tests, tutorial lessons and documentation. They
  also reviewed the code for soundness bugs.

The author has not checked every line of the code they produced. He has reviewed the changes to
see that they do what they should. Every change must also pass the test suite, which checks
every proof in `proofs/` and every tutorial and keyword lesson, including the adversarial cases in
`proofs/soundness/`. Commits made with an AI coding assistant say so in a `Co-Authored-By:`
line. The design of the language, and the responsibility for it, remain the author's.

## Editor support

The command `kurt --lsp` is a language server for editors. It marks the errors and `todo`s at
their lines and shows the reason of each checked line at its end. Hovering over a line shows its
reason too, what a line like `cert 14` or `builtin` prints, and what a theorem rests on. Completion
knows the state at the cursor. The server checks a file when it is opened or saved. It can also
check after each edit, after a short pause. When one open file loads another, it uses the other's
unsaved text.

The [kurt-syntax](https://github.com/harmeling/kurt-syntax) repository has editor support for
`.kurt` files. It has highlighting, comments and indentation, and the clients of the language
server for VS Code, Emacs (Eglot) and Neovim. In VS Code and Emacs it also has LaTeX-style
shortcuts such as `\forall` → `∀`.

- *VS Code*: install the extension "Kurt Proof Language" (`harmeling.kurt-lang`) from the
  [VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=harmeling.kurt-lang).
  Search for "Kurt" in the Extensions view, or run

      code --install-extension harmeling.kurt-lang

  The file `kurt-lang.vsix` of the latest release of kurt-syntax works too:

      curl -LO https://github.com/harmeling/kurt-syntax/releases/latest/download/kurt-lang.vsix
      code --install-extension kurt-lang.vsix

  The extension comes with Kurt itself and needs only Python 3.10 or newer. An installed `kurt`
  takes precedence.
- *Emacs*: put `kurt-mode.el` and `replacements.json` together in a directory on your load
  path, and add `(require 'kurt-mode)` to your configuration.
- *Vim and Neovim*: use the repository as a plugin, e.g. clone it into
  `~/.vim/pack/plugins/start/kurt-syntax`, or into Neovim's plugin directory.

The editor support is new and not completely tested. VS Code was tried on macOS, Emacs and Neovim
only briefly. Please report what doesn't work. The editors show all errors of a file, as `kurt -a`
does on the command line. Without `-a`, the command line stops at the first error.

## Developing Kurt

    python -m venv .venv
    source .venv/bin/activate
    pip install -e .[dev]
    python -m unittest              # the test suite, including every file in proofs/
    coverage run -m unittest && coverage report

The implementation is the single file `src/kurt/kurt.py`. The theories are in
`src/kurt/theories/`.

The hash in Kurt's first line of output is the beginning of the SHA-256 of the `kurt.py` you are
running. When you compare unexpected behavior with someone else, it tells you whether you run the
same code. The commands `sha256sum kurt.py` (Linux), `shasum -a 256 kurt.py` (macOS) and
`Get-FileHash kurt.py` (PowerShell) compute it. Their first 12 characters are the ones Kurt prints.

## News

New versions of Kurt and other news appear on GitHub. To get them by e-mail,
[watch the repository](https://github.com/harmeling/kurt-lang/subscription), choose *Custom* and tick *Releases* for each new
version with its changes, or *Discussions* for the [announcements](https://github.com/harmeling/kurt-lang/discussions/categories/announcements).
Without a GitHub account, a feed reader can follow the feeds of the [releases](https://github.com/harmeling/kurt-lang/releases.atom)
and of the [announcements](https://github.com/harmeling/kurt-lang/discussions/categories/announcements.atom). Questions and ideas are
welcome in the discussions. A bug belongs in the [issues](https://github.com/harmeling/kurt-lang/issues).

## How to cite

When you use Kurt in your work, please cite the paper:

```bibtex
@misc{harmeling2026kurt,
  author        = {Stefan Harmeling},
  title         = {Kurt Proof Language: Made for Human Understanding and Automated Checking, with Ten Open Problems},
  year          = {2026},
  eprint        = {2612.20362},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LO},
  url           = {https://arxiv.org/abs/2612.20362}
}
```

GitHub's "Cite this repository" button gives the same from `CITATION.cff`.

## License

[MIT](./LICENSE) © 2016-2026 Stefan Harmeling. When you use Kurt, please cite the paper as above and link back
to this repository. A star on GitHub is also welcome.
