#!/usr/bin/env python3
"""Run the Linux tests that failed last on the same pull request, before the full jobs reach them

  ci_failures.py find REPO BRANCH RUN FILE   write what failed in the newest earlier run of ci.yml
                                             for BRANCH that had a failed test
  ci_failures.py run FILE                    run those tests

This adds a run and replaces none: the planned jobs still run every test they hold. When the
earlier results cannot be read, nothing runs early and the job says so. Each test runs with the
command of the job that holds it, since the crates a command builds decide each other's features,
and `run` fails unless exactly the named tests ran.
"""

from __future__ import annotations

import json
import os
import re
import shlex
import subprocess
import sys
from collections import defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

from ci_impact import CLI, XTASK, Target, Workspace
from ci_slice import WORD, Slicer, Unplaced
from ci_tests import HOST, ROOT, SUMMARY, Check, fail, job_command, unit_flag, workspace_at
from ci_timings import ANSI, LINE, github
from rust_items import Kind

# past this many, the full jobs report as soon as these would
LIMIT = 20
RUNS = 8
TEST = re.compile(r"^test ([\w:]+)(?: - should panic)? \.\.\. FAILED$")
TOTAL = re.compile(r"^test result: FAILED\.")
RERUN = re.compile(r"^error: test failed, to rerun pass `(?:-p ([\w-]+) )?(?:--test (\w+)|(--lib|--bins?\b.*))`$")
# the line of ci_tests.py for a binary it runs without cargo
DIRECT = re.compile(r"^\+ \S*/(\w+)-[0-9a-f]{16}(?: |$)")
JOB = re.compile(r"^(?:test \([\w-]+(?: \d+/\d+)?\)|soundness \(\d+/\d+\)|host(?: \(\w+\))?|quick-gate)$")
# cargo's line for a binary it starts
RUNNING = re.compile(r"^ +Running .+ \(\S*/build/([\w-]+)/[0-9a-f]+/out/(\w+)-[0-9a-f]+\)$")


@dataclass(frozen=True, order=True)
class Failure:
    """One test, and the test target of the package that holds it; no suite means its unit tests"""
    package: str
    suite: str | None
    test: str

    @property
    def target(self) -> Target:
        return Target(self.package, self.suite)

    def __str__(self) -> str:
        return f"{self.package} {self.suite or 'unit tests'} {self.test}"


def failures(job: str, log: str) -> list[Failure]:
    """The failed tests of a job's log that name their target"""
    blocks, reruns, block, direct = [], [], [], None
    for raw in log.splitlines():
        text = found[3] if (found := LINE.match(ANSI.sub("", raw))) else raw
        if found := TEST.match(text):
            block.append(found[1])
        elif text.startswith("+ "):
            direct = found[1] if (found := DIRECT.match(text)) else None
        elif TOTAL.match(text):
            blocks.append(block)
            block = []
            if direct:
                reruns.append((CLI, None if direct == CLI else direct))
        elif found := RERUN.match(text):
            alone = HOST if job.startswith("host") else XTASK
            reruns.append((found[1] or alone, found[2]))
    if len(blocks) != len(reruns):
        print(f"{job}: {len(blocks)} failed binaries but {len(reruns)} named targets",
              file=sys.stderr)
        return []
    return [Failure(package, suite, test)
            for (package, suite), tests in zip(reruns, blocks) for test in tests]


def named(slicer: Slicer, failure: Failure) -> bool:
    """Whether the sources still hold the test and run it on Linux, as far as they can tell"""
    package = slicer.workspace.packages.get(failure.package)
    if package is None:
        return False
    if failure.suite:
        entries = [f"tests/{failure.suite}.rs", f"tests/{failure.suite}/main.rs"]
    else:
        entries = ["src/main.rs"] if unit_flag(failure.target) == "--bins" else ["src/lib.rs", "lib.rs"]
    entry = next((path for name in entries if (slicer.workspace.root / (path := package.root + name)).is_file()), None)
    if entry is None:
        return False
    try:
        crate = slicer.crate(entry)
    except Unplaced:
        return True
    if found := [item for item in crate.items if item.kind is Kind.TEST and item.test_name == failure.test]:
        return any(item.runs_on("linux") is not False for item in found)
    # a macro writes the tests that no source spells out, from words of the calls around them
    path = failure.test.split("::")
    macros = [item for item in crate.items if item.kind in {Kind.MACRO, Kind.CALL}
              and path[:len(item.module)] == list(item.module)]
    given = {word for item in macros for word in WORD.findall(item.text)}
    return any(set(path[len(item.module):]) <= given for item in macros)


def present(workspace: Workspace, found: Iterable[Failure]) -> list[Failure]:
    """The failures whose tests are still there to run"""
    slicer = Slicer(workspace, {}, "linux")
    kept = []
    for failure in dict.fromkeys(found):
        if named(slicer, failure):
            kept.append(failure)
        else:
            print(f"::notice::{failure} failed last, and no source names a test to run for it now")
    return kept


def last_failures(repo: str, branch: str, current: int) -> list[Failure]:
    runs = json.loads(github(f"workflows/ci.yml/runs?event=pull_request&per_page=30"
                             f"&branch={quote(branch, safe='')}"))["workflow_runs"]
    earlier = [run for run in runs if run["id"] < current
               and (run["head_repository"] or {}).get("full_name") == repo]
    passed: set[str] = set()
    for run in earlier[:RUNS]:
        if run["conclusion"] == "success":
            return []
        jobs = [json.loads(line) for line in github(
            f"runs/{run['id']}/jobs?per_page=100", "--paginate",
            "--jq", ".jobs[] | {id, name, conclusion}").splitlines()]
        # a job that has passed since ran the tests that failed in it before
        failed = [job for job in jobs if job["conclusion"] == "failure" and JOB.match(job["name"])
                  and job["name"] not in passed]
        if found := [failure for job in failed
                     for failure in failures(job["name"], github(f"jobs/{job['id']}/logs"))]:
            return found
        passed |= {job["name"] for job in jobs if job["conclusion"] == "success"}
    return []


def checks(found: Iterable[Failure]) -> dict[Target, tuple[Check, int]]:
    """The command for the failures of each target, and how many tests it must run"""
    targets: dict[Target, list[str]] = defaultdict(list)
    for failure in found:
        targets[failure.target].append(failure.test)
    return {target: (Check("failed-last", f"{target.package} {target.suite or 'unit tests'}",
                           job_command(target).exactly(names)), len(names))
            for target, names in targets.items()}


@dataclass(frozen=True)
class Ran:
    """The tests one binary ran"""
    binary: tuple[str, str]
    passed: int
    failed: int
    ignored: int


def results(lines: Iterable[str]) -> Iterator[Ran]:
    """What each binary that cargo started ran"""
    binary = None
    for raw in lines:
        text = ANSI.sub("", raw.rstrip("\n"))
        if text.lstrip().startswith(("Running ", "Doc-tests ")):
            binary = (found[1], found[2]) if (found := RUNNING.match(text)) else None
        elif (counts := SUMMARY.match(text)) and binary:
            yield Ran(binary, *map(int, counts.groups()[:3]))


def refusal(target: Target, wanted: int, status: int, ran: Iterable[Ran]) -> str | None:
    """Why a command that ran `wanted` tests of `target` did not pass; None when it did"""
    binary = (target.package, target.suite or target.package.replace("-", "_"))
    mine = [found for found in ran if found.binary == binary]
    if not mine:
        return "the tests did not start"
    count, ignored = sum(r.passed + r.failed for r in mine), sum(r.ignored for r in mine)
    if count != wanted or ignored:
        return f"{count} of the {wanted} named tests ran, and {ignored} were ignored"
    return f"exit {status}" if status else None


def echoed(lines: Iterable[str]) -> Iterator[str]:
    for line in lines:
        sys.stdout.write(line)
        sys.stdout.flush()
        yield line


def run(found: Iterable[Failure]) -> bool:
    passed = True
    for target, (check, wanted) in checks(found).items():
        print("+ " + shlex.join(check.command), flush=True)
        with subprocess.Popen(check.command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT) as process:
            assert process.stdout is not None
            ran = list(results(echoed(process.stdout)))
        if why := refusal(target, wanted, process.returncode, ran):
            print(f"{check.owner}: {why}", file=sys.stderr)
            check.failure(process.returncode or 1)
            passed = False
    return passed


def main(args: list[str]) -> None:
    match args:
        case ["find", repo, branch, current, file]:
            try:
                found = last_failures(repo, branch, int(current))
            except (subprocess.CalledProcessError, KeyError, ValueError) as error:
                print(f"::warning::could not read the earlier results: {error}")
                found = []
            found = present(workspace_at(Path(__file__).parents[1]), found)
            for failure in found:
                print(f"failed last: {failure}")
            if len(found) > LIMIT:
                print(f"running the first {LIMIT} of {len(found)}")
            Path(file).write_text(json.dumps(
                [[f.package, f.suite, f.test] for f in found[:LIMIT]]))
            if output := os.environ.get("GITHUB_OUTPUT"):
                with open(output, "a") as out:
                    out.write(f"found={str(bool(found)).lower()}\n")
                    caches = sorted({job_command(f.target).cache for f in found[:LIMIT]})
                    out.write(f"caches={json.dumps(caches, separators=(',', ':'))}\n")
        case ["run", file]:
            found = [Failure(*entry) for entry in json.loads(Path(file).read_text())]
            if not run(found):
                sys.exit(1)
        case _:
            fail(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
