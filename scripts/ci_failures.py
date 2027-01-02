#!/usr/bin/env python3
"""Run the Linux tests that failed last on the same pull request, before the full jobs reach them

  ci_failures.py find REPO BRANCH RUN FILE   write what failed in the newest earlier run of ci.yml
                                             for BRANCH that had a failed test
  ci_failures.py run FILE                    run those tests

This adds a run and replaces none: the planned jobs still run every test they hold. When the
earlier results cannot be read, nothing runs early and the job says so.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

from ci_impact import CLI, XTASK, Workspace
from ci_tests import Check, fail, profile_args, run_checks, workspace_at
from ci_timings import ANSI, LINE, github

# past this many, the full jobs report as soon as these would
LIMIT = 20
RUNS = 8
TEST = re.compile(r"^test ([\w:]+)(?: - should panic)? \.\.\. FAILED$")
TOTAL = re.compile(r"^test result: FAILED\.")
RERUN = re.compile(r"^error: test failed, to rerun pass `(?:-p ([\w-]+) )?(?:--test (\w+)|(--lib|--bins?\b.*))`$")
# the line of ci_tests.py for a binary it runs without cargo
DIRECT = re.compile(r"^\+ \S*/(\w+)-[0-9a-f]{16}(?: |$)")
JOB = re.compile(r"^(?:test \([\w-]+(?: \d+/\d+)?\)|soundness \(\d+/\d+\)|host(?: \(\w+\))?|quick-gate)$")
HOST = "warpspec-host"


@dataclass(frozen=True, order=True)
class Failure:
    """One test, and the test target of the package that holds it; no suite means its unit tests"""
    package: str
    suite: str | None
    test: str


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


def present(workspace: Workspace, found: Iterable[Failure]) -> list[Failure]:
    """The failures whose package and suite still exist"""
    return [f for f in dict.fromkeys(found)
            if (package := workspace.packages.get(f.package))
            and (f.suite is None or f.suite in package.suites)]


def last_failures(repo: str, branch: str, current: int) -> list[Failure]:
    runs = json.loads(github(f"workflows/ci.yml/runs?event=pull_request&per_page=30"
                             f"&branch={quote(branch, safe='')}"))["workflow_runs"]
    earlier = [run for run in runs if run["id"] < current
               and (run["head_repository"] or {}).get("full_name") == repo]
    for run in earlier[:RUNS]:
        if run["conclusion"] == "success":
            return []
        jobs = [json.loads(line) for line in github(
            f"runs/{run['id']}/jobs?per_page=100", "--paginate",
            "--jq", ".jobs[] | {id, name, conclusion}").splitlines()]
        failed = [job for job in jobs if job["conclusion"] == "failure" and JOB.match(job["name"])]
        if found := [failure for job in failed
                     for failure in failures(job["name"], github(f"jobs/{job['id']}/logs"))]:
            return found
    return []


def checks(found: Iterable[Failure]) -> list[Check]:
    targets = defaultdict(list)
    for failure in found:
        targets[failure.package, failure.suite].append(failure.test)
    planned = []
    for (package, suite), tests in targets.items():
        if package == HOST:
            features = "dynamic,lean" if suite == "model_abi" else "lean"
            where = ("--release", "--manifest-path", "crates/host/Cargo.toml",
                     "--features", features)
        elif package == XTASK:
            where = (*profile_args(), "--manifest-path", "xtask/Cargo.toml")
        else:
            where = (*profile_args(), "-p", package)
        target = ("--test", suite) if suite else ("--bins",) if package == CLI else ("--lib",)
        planned.append(Check("failed-last", f"{package} {suite or 'unit tests'}", (
            "cargo", "test", "--locked", *where, *target, "--", "--exact", *tests)))
    return planned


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
                print(f"failed last: {failure.package} {failure.suite or 'unit tests'} {failure.test}")
            if len(found) > LIMIT:
                print(f"running the first {LIMIT} of {len(found)}")
            Path(file).write_text(json.dumps(
                [[f.package, f.suite, f.test] for f in found[:LIMIT]]))
            if output := os.environ.get("GITHUB_OUTPUT"):
                with open(output, "a") as out:
                    out.write(f"found={str(bool(found)).lower()}\n")
        case ["run", file]:
            found = [Failure(*entry) for entry in json.loads(Path(file).read_text())]
            if not run_checks(checks(found)):
                sys.exit(1)
        case _:
            fail(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
