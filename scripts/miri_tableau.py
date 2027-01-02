#!/usr/bin/env python3
"""Runs warpspec-tableau's library tests under Miri, each in its own process

The tests come from `--list`, so a new test runs without being named here. Each process must
report that its one test passed and that it filtered out every other.
"""

from __future__ import annotations

import os
import subprocess
import sys
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor, as_completed

from ci_tests import ROOT, SUMMARY

MIRI = ("cargo", "miri", "test", "--locked", "-p", "warpspec-tableau", "--no-default-features",
        "--lib", "--")

# these build automata or schedules too large to interpret within minutes
TOO_LARGE = frozenset({
    "gba::tests::a_deeply_nested_leads_to_expands_within_a_small_budget",
    "gba::tests::an_expansion_accepts_the_lassos_its_nested_formula_holds_on",
    "gba::tests::promise_automata_accept_the_expansions_lassos",
    "gba::tests::promise_automaton_stops_at_max_nodes_before_product_blowup",
    "tlc_schedule::tests::a_failing_tick_stops_the_schedule_build_at_once",
})

# the longest tests; starting them first only shortens the run
LONGEST = ("::nodes_abc", "::nodes_ab", "::nodes_ac", "::nodes_bc", "::node_a")


def run_miri(*args: str) -> tuple[int, str]:
    result = subprocess.run([*MIRI, *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    return result.returncode, result.stdout


def listed(output: str) -> list[str]:
    return [line.removesuffix(": test") for line in output.splitlines() if line.endswith(": test")]


def selected(names: list[str]) -> list[str]:
    """Every listed test but the ones too large, the longest first"""
    if len(set(names)) != len(names):
        raise SystemExit("miri_tableau.py: duplicate test name")
    if missing := sorted(TOO_LARGE.difference(names)):
        raise SystemExit(f"miri_tableau.py: no tests named {', '.join(missing)}")
    chosen = [name for name in names if name not in TOO_LARGE]
    if not chosen:
        raise SystemExit("miri_tableau.py: no tests to run")

    def rank(name: str) -> int:
        return next((i for i, end in enumerate(LONGEST) if name.endswith(end)), len(LONGEST))

    return sorted(chosen, key=rank)


def passed_alone(status: int, output: str, total: int) -> bool:
    """Whether one test passed and libtest filtered out the other `total - 1`"""
    summaries = [tuple(map(int, m.groups())) for m in map(SUMMARY.match, output.splitlines()) if m]
    return status == 0 and summaries == [(1, 0, 0, total - 1)]


def check(run: Callable[..., tuple[int, str]], workers: int) -> list[str]:
    """Runs every selected test and returns the ones that did not pass"""
    status, output = run("--list")
    if status != 0:
        print(output, flush=True)
        raise SystemExit(f"miri_tableau.py: listing the tests failed with exit {status}")
    names = listed(output)
    tests = selected(names)
    print(f"{len(tests)} of {len(names)} tests, {workers} at a time", flush=True)

    def timed(name: str) -> tuple[int, str, float]:
        start = time.monotonic()
        return *run("--exact", name), time.monotonic() - start

    wrong = []
    with ThreadPoolExecutor(workers) as pool:
        jobs = {pool.submit(timed, name): name for name in tests}
        for job in as_completed(jobs):
            name, (status, output, seconds) = jobs[job], job.result()
            ok = passed_alone(status, output, len(names))
            print(f"{'ok' if ok else 'FAILED'} {name} ({seconds:.1f}s)", flush=True)
            if not ok:
                print(output, flush=True)
                wrong.append(name)
    return sorted(wrong)


if __name__ == "__main__":
    if wrong := check(run_miri, os.cpu_count() or 1):
        raise SystemExit(f"miri_tableau.py: {len(wrong)} tests did not pass: {', '.join(wrong)}")
