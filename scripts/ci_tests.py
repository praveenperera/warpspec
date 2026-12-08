#!/usr/bin/env python3
"""The Linux test parts of .github/workflows/ci.yml, which run side by side

ci.yml's matrix comes from `matrix`, and each of its jobs runs one part with `run`, so the
parts and the shards are decided here alone:

  crates           cargo test for every workspace crate but warpspec, doc tests included
  cli              warpspec's unit tests and every integration suite not sharded below
  xtask            xtask's tests but the ones that need TLC
  <suite> K/N      the Kth of N shards of a warpspec suite in SHARDED

A suite is split test by test: its tests, as `--list` names them, are sorted and the Kth
shard takes every Nth from the Kth, so each test runs in exactly one shard and a new test or
module joins one by itself. Each shard then checks that libtest ran exactly the tests it was
given, so a filter that matched more or fewer fails the job, and refuses libtest arguments
that could change which tests run (filters, `--skip`, `--exact`, `--ignored`). A new suite under cli/tests runs
in `cli` unless it is added to SHARDED

  ci_tests.py matrix                      the matrix ci.yml runs, as `matrix=<json>`
  ci_tests.py run PART [K/N] [-- ARGS]    runs PART, with ARGS for libtest
  ci_tests.py plan SUITE                  lists SUITE's shards and checks that they cover it
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# warpspec suites too slow for one job, and how many shards each runs in (soundness_audit
# reached 38 to 46 minutes per shard on a hosted runner when it ran in 3)
SHARDED = {"check": 4, "soundness_audit": 6}

# xtask's suites that run TLC, which needs java and tla2tools.jar (fuzztla-nightly.yml runs
# fuzz_diff.rs)
XTASK_NEEDS_TLC = {"trace_validate", "fuzz_diff"}

# libtest options a shard may pass on, none of which changes which tests run; a filter,
# `--skip`, `--exact` or `--ignored` could swap a shard's tests for others of the same count
SHARD_FLAGS = {"--nocapture", "--show-output", "-q", "--quiet", "--report-time", "--shuffle"}
SHARD_OPTIONS = {"--test-threads", "--color", "--format", "--shuffle-seed", "-Z"}

# libtest threads per suite unless the caller names its own: check's tests each spawn rustc
# and warpspec, and even 2 at once (a wide frontier spilling beside another test)
# ran a 16 GB hosted runner out of memory (exit 143), so check runs one test at a time
SHARD_THREADS = {"check": 1}

# unsharded CLI suites that spawn multiple concurrent cargo/rustc builds per test and OOM
# a 16 GB hosted runner (exit 143) at default parallelism; run one test at a time inside `cli`
SERIAL_CLI = {"cache_eviction"}

SUMMARY = re.compile(
    r"^test result: \w+\. (\d+) passed; (\d+) failed; (\d+) ignored; \d+ measured; "
    r"(\d+) filtered out"
)


def fail(message):
    print(f"ci_tests.py: {message}", file=sys.stderr)
    sys.exit(2)


def cargo(*args, capture=False):
    """Runs cargo from the repository root; its stdout when `capture`"""
    command = ["cargo", *args]
    print("+ " + " ".join(command), file=sys.stderr, flush=True)
    if capture:
        return subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
    subprocess.run(command, cwd=ROOT, check=True)
    return None


def test_targets(package, manifest="Cargo.toml"):
    """The names of `package`'s integration test targets, as cargo finds them"""
    meta = json.loads(
        cargo("metadata", "--locked", "--no-deps", "--format-version", "1",
              "--manifest-path", str(ROOT / manifest), capture=True)
    )
    for p in meta["packages"]:
        if p["name"] == package:
            return sorted(t["name"] for t in p["targets"] if "test" in t["kind"])
    fail(f"no package {package} in {manifest}")


def cli_suites():
    """warpspec's integration suites, refusing a SHARDED or SERIAL_CLI suite that no longer exists,
    whose tests would otherwise run nowhere"""
    suites = test_targets("warpspec")
    missing = sorted((set(SHARDED) | SERIAL_CLI) - set(suites))
    if missing:
        fail(f"SHARDED/SERIAL_CLI names suites warpspec does not have: {', '.join(missing)}")
    return suites


def matrix():
    parts = [
        # each cache key is saved by one job only; the shards build what `cli` builds
        {"name": "crates", "part": "crates", "shard": "", "cache": "crates", "save": True},
        {"name": "cli", "part": "cli", "shard": "", "cache": "cli", "save": True},
        {"name": "xtask", "part": "xtask", "shard": "", "cache": "xtask", "save": True},
    ]
    for suite, n in SHARDED.items():
        for k in range(1, n + 1):
            parts.append({"name": f"{suite} {k}/{n}", "part": suite, "shard": f"{k}/{n}",
                          "cache": "cli", "save": False})
    print("matrix=" + json.dumps({"include": parts}, separators=(",", ":")))


def listed(suite):
    """The tests in warpspec's `suite`, as libtest lists them, sorted"""
    out = cargo("test", "--locked", "-p", "warpspec", "--test", suite, "--",
                "--list", "--format", "terse", capture=True)
    names = sorted(line[: -len(": test")] for line in out.splitlines() if line.endswith(": test"))
    if not names:
        fail(f"{suite} lists no tests")
    return names


def shards(names, n):
    """`names` split into `n` shards, the kth taking every nth name from the kth"""
    return [names[k::n] for k in range(n)]


def parse_shard(suite, shard):
    try:
        k, n = (int(x) for x in shard.split("/"))
    except ValueError:
        fail(f"a shard is K/N, not {shard!r}")
    if n != SHARDED.get(suite):
        fail(f"{suite} runs in {SHARDED.get(suite)} shards, not {n}")
    if not 1 <= k <= n:
        fail(f"no shard {k} of {n}")
    return k, n


def check_shard_args(extra):
    """Refuses a libtest argument that could change which tests a shard runs"""
    i = 0
    while i < len(extra):
        arg = extra[i]
        name = arg.split("=", 1)[0]
        if arg in SHARD_FLAGS or (name in SHARD_OPTIONS and "=" in arg):
            i += 1
        elif arg in SHARD_OPTIONS and i + 1 < len(extra):
            i += 2
        else:
            fail(f"a shard runs only its own tests, so it takes none of {arg!r}; libtest options "
                 f"it accepts: {', '.join(sorted(SHARD_FLAGS | SHARD_OPTIONS))}")


def run_shard(suite, shard, extra):
    k, n = parse_shard(suite, shard)
    check_shard_args(extra)
    threads = SHARD_THREADS.get(suite)
    if threads is not None and not any(a.split("=", 1)[0] == "--test-threads" for a in extra):
        extra = [*extra, f"--test-threads={threads}"]
    names = listed(suite)
    mine = shards(names, n)[k - 1]
    print(f"{suite} shard {k}/{n}: {len(mine)} of {len(names)} tests", file=sys.stderr, flush=True)
    run_exact(suite, mine, len(names), extra)


def run_exact(suite, names, total, extra):
    """Runs exactly `names` of warpspec's `suite`, which holds `total` tests, and fails unless
    libtest ran each of them and filtered out the rest"""
    command = ["cargo", "test", "--locked", "-p", "warpspec", "--test", suite, "--", "--exact",
               *names, *extra]
    print(f"+ cargo test --locked -p warpspec --test {suite} -- --exact <{len(names)} tests> "
          + " ".join(extra), file=sys.stderr, flush=True)
    proc = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, text=True, bufsize=1)
    summaries = []
    for line in proc.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        if m := SUMMARY.match(line):
            summaries.append(tuple(int(x) for x in m.groups()))
    status = proc.wait()
    if len(summaries) != 1:
        fail(f"{suite} printed {len(summaries)} test summaries, not 1 (exit {status})")
    passed, failed, ignored, filtered = summaries[0]
    ran = passed + failed + ignored
    if (ran, filtered) != (len(names), total - len(names)):
        fail(f"{suite} was given {len(names)} of {total} tests, but libtest ran {ran} and "
             f"filtered out {filtered}")
    if status != 0:
        sys.exit(status)


def run(part, shard, extra):
    if part in SHARDED:
        if shard is None:
            fail(f"{part} runs as shards: run {part} K/{SHARDED[part]}")
        run_shard(part, shard, extra)
        return
    if shard is not None:
        fail(f"{part} is not sharded")
    tail = ["--", *extra] if extra else []
    if part == "crates":
        cargo("test", "--locked", "--workspace", "--exclude", "warpspec", *tail)
    elif part == "cli":
        all_suites = [s for s in cli_suites() if s not in SHARDED]
        parallel_suites = [s for s in all_suites if s not in SERIAL_CLI]
        serial_suites = [s for s in all_suites if s in SERIAL_CLI]
        tests = [arg for s in parallel_suites for arg in ("--test", s)]
        cargo("test", "--locked", "-p", "warpspec", "--bins", *tests, *tail)
        has_threads = any(a.split("=", 1)[0] == "--test-threads" for a in extra)
        serial_extra = extra if has_threads else [*extra, "--test-threads=1"]
        for s in serial_suites:
            cargo("test", "--locked", "-p", "warpspec", "--test", s, "--", *serial_extra)
    elif part == "xtask":
        suites = [s for s in test_targets("xtask", "xtask/Cargo.toml") if s not in XTASK_NEEDS_TLC]
        tests = [arg for s in suites for arg in ("--test", s)]
        cargo("test", "--locked", "--manifest-path", "xtask/Cargo.toml", "--lib", "--bins", *tests,
              *tail)
        cargo("run", "--locked", "--manifest-path", "xtask/Cargo.toml", "--", "gen", "models",
              "--check")
    else:
        fail(f"no part {part}")


def plan(suite):
    """Prints `suite`'s shards and checks that every test is in exactly one"""
    if suite not in SHARDED:
        fail(f"{suite} is not in SHARDED")
    names = listed(suite)
    split = shards(names, SHARDED[suite])
    seen = [name for shard in split for name in shard]
    if sorted(seen) != names or len(set(seen)) != len(seen):
        fail(f"{suite}'s shards do not cover its {len(names)} tests exactly once")
    for k, shard in enumerate(split, 1):
        print(f"{suite} {k}/{len(split)}: {len(shard)} tests")
        for name in shard:
            print(f"  {name}")
    print(f"{suite}: {len(names)} tests in {len(split)} shards, each in exactly one")


def main(argv):
    args, extra = argv, []
    if "--" in argv:
        i = argv.index("--")
        args, extra = argv[:i], argv[i + 1:]
    match args:
        case ["matrix"]:
            matrix()
        case ["run", part]:
            run(part, None, extra)
        case ["run", part, shard]:
            run(part, shard, extra)
        case ["plan", suite]:
            plan(suite)
        case _:
            print(__doc__, file=sys.stderr)
            sys.exit(2)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode or 1)
