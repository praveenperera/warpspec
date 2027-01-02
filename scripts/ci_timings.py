#!/usr/bin/env python3
"""Record how long tests took on CI runners, so ci_tests.py can balance its shards

  ci_timings.py RUN                        print each job's name and id for a workflow run
  ci_timings.py RUN KEY THREADS PATTERN    replace KEY in scripts/ci_test_timings.json with the
                                           durations in the logs of the jobs PATTERN matches

KEY `cli` or `rustc-cli` records whole suites from libtest's own totals, and `macos-cli` or
`windows-cli` what each job of that system runs of warpspec. Any other KEY records single tests,
and one that failed keeps the time it had. libtest prints only when a test finishes, so a start is
inferred: THREADS workers take the tests in listed order and each one starts its next test when it
finishes one.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime

from ci_tests import METAL, TIMINGS_PATH, UNIT_TESTS, fail, platform_shards

WHOLE_SUITES = {"cli", "rustc-cli"}
PLATFORMS = {"macos-cli": "macos", "windows-cli": "windows"}
ANSI = re.compile(r"\x1b\[[0-9;]*m")
LINE = re.compile(r"^(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)(\.\d+)?Z (.*)$")
# cargo's line for a binary it runs, and the line of ci_tests.py for one it runs itself
BINARY = re.compile(r"^(?:\s*Running .*\(|\+ )\S*[/\\](\w+)-[0-9a-f]{16}(?:\.exe)?(?:\)| |$)")
SHARD = re.compile(r"\b(\d+)/\d+\b")
START = re.compile(r"^running \d+ tests?$")
TEST = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored)")
TOTAL = re.compile(r"^test result: .* finished in ([\d.]+)s$")


def entries(log: str):
    """Each line's time in seconds and its text"""
    for raw in log.splitlines():
        if found := LINE.match(ANSI.sub("", raw)):
            stamp = datetime.fromisoformat(found[1] + "+00:00").timestamp()
            yield stamp + float(found[2] or 0), found[3]


def binary_seconds(log: str) -> list[tuple[str, float]]:
    """Each binary a job ran and its total, in order. Cargo runs one at a time, but its stderr can
    overtake the stdout of the one before"""
    texts = [text for _, text in entries(log)]
    binaries = [found[1] for text in texts if (found := BINARY.match(text))]
    totals = [float(found[1]) for text in texts if (found := TOTAL.match(text))]
    if len(binaries) != len(totals):
        fail(f"{len(binaries)} test binaries ran but {len(totals)} totals were printed")
    return [(binary, max(0.01, seconds)) for binary, seconds in zip(binaries, totals)]


def suite_seconds(log: str) -> dict[str, float]:
    return {binary: seconds for binary, seconds in binary_seconds(log) if binary != "warpspec"}


def platform_seconds(log: str, units: list[str]) -> dict[str, float]:
    """What a macOS or Windows job took for each of its `units`"""
    shards = iter(unit for unit in units if unit.startswith("tlc "))
    names = {"warpspec": UNIT_TESTS, "warpspec_metal": METAL}
    seconds = {next(shards, binary) if binary == "tlc" else names.get(binary, binary): took
               for binary, took in binary_seconds(log)}
    if sorted(seconds) != sorted(units):
        fail(f"the job ran {', '.join(sorted(seconds))}, not its shard of this checkout: "
             f"{', '.join(sorted(units))}")
    return seconds


def test_seconds(log: str, threads: int) -> dict[str, float]:
    seconds = {}
    begun, finished = None, []
    for at, text in entries(log):
        if START.match(text):
            begun, finished = at, []
        elif begun is not None and (found := TEST.match(text)):
            finished.append((found[1], found[2], at))
        elif begun is not None and TOTAL.match(text):
            waiting = iter(sorted(name for name, _, _ in finished))
            started = {name: begun for _, name in zip(range(threads), waiting)}
            for name, status, at in finished:
                if (following := next(waiting, None)) is not None:
                    started[following] = at
                if status == "ok":
                    # output of parallel tests can arrive out of order
                    seconds[name] = max(0.01, round(at - started.get(name, at), 2))
            begun = None
    return seconds


def unmeasured(log: str, recorded: dict[str, float], old: dict[str, float]) -> dict[str, float]:
    """The `old` times of the tests that ran in `log` without a new one"""
    ran = (found[1] for _, text in entries(log) if (found := TEST.match(text)))
    return {name: old[name] for name in ran if name in old and name not in recorded}


def github(path: str, *args: str) -> str:
    return subprocess.run(["gh", "api", f"repos/{{owner}}/{{repo}}/actions/{path}", *args],
                          check=True, capture_output=True, text=True).stdout


def main(args: list[str]) -> None:
    if len(args) not in (1, 4):
        fail(__doc__)
    listed = github(f"runs/{args[0]}/jobs?per_page=100", "--paginate",
                    "--jq", ".jobs[] | [.id, .name, .conclusion] | @tsv")
    jobs = [line.split("\t") for line in listed.splitlines()]
    if len(args) == 1:
        print(listed, end="")
        return
    _, key, threads, pattern = args
    chosen = [job for job in jobs if re.fullmatch(pattern, job[1])]
    if not chosen:
        fail(f"no job matches {pattern}")
    if unfinished := [name for _, name, end in chosen if end not in ("success", "failure")]:
        fail(f"only finished jobs give durations: {', '.join(unfinished)}")
    with ThreadPoolExecutor(8) as pool:
        logs = list(pool.map(lambda job: github(f"jobs/{job[0]}/logs"), chosen))
    recorded = {}
    for (_, name, _), log in zip(chosen, logs):
        if key in PLATFORMS:
            if (shard := SHARD.search(name)) is None:
                fail(f"{name} names no shard")
            recorded |= platform_seconds(log, platform_shards(PLATFORMS[key])[int(shard[1]) - 1])
        elif key in WHOLE_SUITES:
            recorded |= suite_seconds(log)
        else:
            recorded |= test_seconds(log, int(threads))
    if not recorded:
        fail("the logs hold no test results")
    timings = json.loads(TIMINGS_PATH.read_text())
    if key not in PLATFORMS and key not in WHOLE_SUITES:
        for log in logs:
            recorded |= unmeasured(log, recorded, timings.get(key, {}))
    timings[key] = dict(sorted(recorded.items()))
    TIMINGS_PATH.write_text(json.dumps(timings, indent=2) + "\n")
    print(f"{key}: {len(recorded)} durations, {sum(recorded.values()) / 60:.1f} test minutes")


if __name__ == "__main__":
    main(sys.argv[1:])
