#!/usr/bin/env python3
"""Grade a student's solution of an exercise of exercises/.

    python3 scripts/grade_exercise.py exercises/01-knights-and-knaves/2-two-islanders.kurt solution.kurt
    python3 scripts/grade_exercise.py --budget 60 EXERCISE SOLUTION     # 60 s of search per line (default 30)

The solution is checked as Kurt's `--strict` checks it (no `use`, `todo` or `chain`, every symbol
declared), with all its errors (`--all-errors`: an error doesn't stop the check, the claim stays
open), next to a copy of the exercise's own `theory/` directory, which is trusted (as with `-p`):
the student's file must prove everything from the scene, and from the theories that come with
Kurt. Then each top-level `show` of the exercise is looked up in the solution (`CheckResult.proof_of`,
in the solution's own notation: `A ⇒ B` and `A implies B` are the same statement, the order of the
statements doesn't matter): it is `proved` (a proof that rests on no `todo` and no error), or
`admitted` (a `todo` in its proof, an error), `assumed` (`use`), `loaded` (from a file, not proved
here), or `missing` (not stated at the top level, changed, or withdrawn with `break`); with the
exercise's label, if it has one. The solution may add lemmas of its own, and may load only what
the exercise loads (directly or through the scene): a file that states an answer is no proof. What
the exercise loads is read from its `load` lines and those of the files they load, without checking
the exercise (todo 70 d: that took about as long as the solution; tests/test_exercises.py checks
the exercises).

Each line gets a budget of search time (`--budget SECONDS`, 30 by default, 0 for none): a line
that takes longer -- a false claim can take minutes -- fails with a `ResourceError`, which the
report shows apart from a rejection (the line is neither proved nor refuted; a larger budget may
decide it).

Prints what it found, and exits with 0 for a solution that is complete -- checked without an
error, every statement of the exercise proved, nothing else loaded --, with 2 for one that is not
decided -- nothing wrong but lines that ran out of their budget (no verdict, todo 70 c: not counted
against the student; a larger budget decides it) --, and with 1 otherwise.
"""
import argparse
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
import kurt.kurt as kurt   # noqa: E402

BLOCK_KEYWORDS = ('proof', 'qed')


def top_level_lines(text: str) -> list[str]:
    # the lines at the top level, without comments and with single spaces; a `show` with its
    # label, but not its `proof` ... `qed`
    lines = []
    for line in text.splitlines():
        if not line.strip() or line[0].isspace():
            continue
        code = re.sub(r'\s*;.*$', '', line).strip()
        if code and code not in BLOCK_KEYWORDS:
            lines.append(re.sub(r'\s+', ' ', code))
    return lines


def required_statements(exercise_text: str) -> list[str]:
    # the top-level `show` lines of the exercise, as written (with their labels)
    return [line for line in top_level_lines(exercise_text) if line.startswith('show ')]


DEFAULT_BUDGET = 30.0      # seconds of search per line


def static_loads(path: Path, scene: tuple[str, ...] = (), missing: 'list[str] | None' = None) -> set[str]:
    # the files that `path` loads, directly or through the files it loads: read from their `load` lines
    # and resolved as `load` resolves them (Kurt's theories, the loading file's directory, then the scene),
    # nothing is checked; the names that resolve to no file go to `missing`
    def resolve(name: str, from_file: str) -> 'str | None':
        found = kurt.resolve_load(name, from_file)
        for directory in scene if found is None else ():
            candidate = Path(directory) / (name if name.endswith('.kurt') else name + '.kurt')
            if candidate.is_file():
                return str(candidate)
        return found
    found: set[str] = set()
    todo = [str(path)]
    while todo:
        current = todo.pop()
        try:
            lines = Path(current).read_text(encoding='utf-8').splitlines()
        except OSError:
            continue
        for line in lines:
            m = re.match(r'\s*load\s+(.*?)\s*(;.*)?$', line)
            for name in kurt.split_filenames(m.group(1)) if m else []:
                loaded = resolve(name, current)
                if loaded is None and missing is not None:
                    missing.append(name)
                if loaded is not None and os.path.realpath(loaded) not in found:
                    found.add(os.path.realpath(loaded))
                    todo.append(loaded)
    return found


COMPLETE, NOT_DECIDED, NOT_COMPLETE = 'COMPLETE', 'NOT DECIDED', 'NOT COMPLETE'


def grade(exercise: Path, solution: Path, budget: float = DEFAULT_BUDGET) -> tuple[bool, str]:
    # (complete, report); `budget`: seconds of search per line, 0 for none
    verdict, report = graded(exercise, solution, budget)
    return verdict == COMPLETE, report


def graded(exercise: Path, solution: Path, budget: float = DEFAULT_BUDGET) -> tuple[str, str]:
    # (the verdict, the report): COMPLETE, NOT_DECIDED (only lines without a verdict, their budget used
    # up), or NOT_COMPLETE
    theory = exercise.parent / 'theory'
    exercise_text = exercise.read_text(encoding='utf-8')
    solution_text = solution.read_text(encoding='utf-8')
    with tempfile.TemporaryDirectory() as tmp:
        tmp = os.path.realpath(tmp)   # kurt resolves a loaded file's path; macOS's /tmp is a symlink
        tmp_theory = Path(tmp) / 'theory'
        if theory.is_dir():
            shutil.copytree(theory, tmp_theory)
        else:
            tmp_theory.mkdir()
        checked = Path(tmp) / exercise.name
        # (only the scene and Kurt's theories, not the grader's directory)
        scene = (str(tmp_theory),)
        checked.write_text(exercise_text, encoding='utf-8')      # the exercise itself: what it loads, read from its text
        missing: list[str] = []
        allowed = static_loads(checked, scene, missing)
        if missing:
            return NOT_COMPLETE, f'the exercise itself does not check: it loads {", ".join(f"`{m}`" for m in missing)}, which is not there'
        checked.write_text(solution_text, encoding='utf-8')
        # (with the certificates of Kurt's theories, `.kurtc`, as the command line uses them -- hints the kernel checks
        # again: without them every line of divisibility.kurt was searched again under the student's budget, and
        # under load one of them took more than 30 s, reported at the `load` line of the solution, todo 105)
        result = kurt.check_file(str(checked), session=kurt.Session(kurt.RunConfig(strict=True, all_errors=True, time_limit=budget or None, paths=scene, search_cwd=False, kurtc=True)))
        extra = [os.path.relpath(f, tmp) for f in result.loaded if os.path.realpath(f) not in allowed]
    report = []
    if result.exhausted:
        # (a budget is no verdict: said first, apart from a rejection)
        report.append(f'not decided: line {result.error_line} took more than {budget:g} s of search (the budget; `--budget` raises it)')
    if not result.ok:
        report.append(f'not checked: {len(result.errors)} error{"s" if len(result.errors) != 1 else ""}')
        report += [f'  line {e["line"]}: {e["message"].strip().splitlines()[-1]}'
                   for e in sorted(result.errors, key=lambda e: e['line'] or 0)]
    elif result.todos:
        report.append(f'not complete: {len(result.todos)} todo(s)')
        report += [f'  {todo}' for todo in result.todos]       # (a `todo`, or a claim withdrawn by `break`)
    else:
        report.append('checked (strict)')
    if extra:
        report.append(f'loads {", ".join(f"`{f}`" for f in extra)}, which the exercise does not -- not allowed')
    proved, stated = [], []
    for statement in required_statements(exercise_text):
        status = result.proof_of(statement) or 'missing'
        proved.append(status == 'proved')
        stated.append(status in ('proved', 'admitted'))     # (admitted: its proof has a line without a verdict)
        report.append(f'{status}: {statement.removeprefix("show ")}')
    complete = result.complete and not extra and all(proved) and bool(proved)
    undecided = result.exhausted and not extra and all(e['kind'] == 'ResourceError' for e in result.errors) and all(stated)
    return (COMPLETE if complete else NOT_DECIDED if undecided else NOT_COMPLETE), '\n'.join(report)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or '').strip().split('\n\n')[0], usage=(__doc__ or '').strip().split('\n\n')[1].strip())
    parser.add_argument('exercise', type=Path)
    parser.add_argument('solution', type=Path)
    parser.add_argument('--budget', type=float, default=DEFAULT_BUDGET, metavar='SECONDS',
                        help=f'the search time of one line (default {DEFAULT_BUDGET:g}; 0: no budget)')
    args = parser.parse_args(argv[1:])
    verdict, report = graded(args.exercise, args.solution, budget=max(0.0, args.budget))
    print(report)
    print(verdict)
    return {COMPLETE: 0, NOT_DECIDED: 2}.get(verdict, 1)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
