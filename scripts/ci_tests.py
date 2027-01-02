#!/usr/bin/env python3
"""Test selection for CI and the soundness audit

The jobs of `matrix` and `pr-plan` run these parts:

  crates             cargo test, doc tests included, for every workspace crate but warpspec
                     and those CRATE_JOBS runs, so a new crate joins it
  crates-gen, crates-lir  the same for warpspec-gen and warpspec-lir, the two slowest crates
  cli K/4            the Kth quarter of warpspec's unsharded CPU integration suites, whole
                     suites balanced by recorded duration; the first runs the unit tests too
  cache_eviction     cross_product, cache_eviction and upgrade, each with its own cache
  macos-cli K/2, windows-cli K/2
                     what the full batch runs of warpspec on hosted macOS and Windows: the suites in
                     PLATFORM_CLI, the unit tests and tlc.rs, packed by recorded duration
  macos-core, windows-core
                     the part of those a focused plan runs, with the generator's unit tests
  macos-generator, windows-generator
                     all tests of warpspec-gen and warpspec-cachefile
  xtask              xtask's tests but the ones that need TLC
  rustc-check K/N, rustc-tlc K/N, rustc-cross_product K/N, rustc-cli K/N
                     the suites that compare with the rustc backend, with that comparison on;
                     soundness-audit.yml runs them nightly and before a release
  macos-rustc, windows-rustc
                     the suites in PLATFORM_RUSTC with that comparison on, in the same workflow
  <suite> K/N        the Kth of N shards of a warpspec suite in SHARDED or RELEASE_ONLY_SHARDED

A sharded suite is split test by test: its tests, as `--list` names them, are sorted and either
packed by recorded duration from `scripts/ci_test_timings.json` (longest-processing-time
first, with unmeasured tests weighted at the suite median) or split round-robin (`K`th shard
taking every `N`th test) when no timings are recorded for that suite. Each test runs in
exactly one shard and a new test or module joins one automatically. Each shard then checks
that libtest ran exactly the tests it was given, so a filter that matched more or fewer
fails the job, and refuses libtest arguments that could change which tests run (filters,
`--skip`, `--exact`, `--ignored`). A new suite under tests/ joins one `cli` shard unless it is added
to SHARDED, RELEASE_ONLY_SHARDED, CLI_JOBS, or GPU_ONLY_SUITES. The GPU queue runs the
prebuilt GPU suites separately (`cargo test --locked --test <suite> -- --ignored --test-threads=1`).

  ci_tests.py validate                      checks CI wiring, timings and audit skip policy
  ci_tests.py fast-local [--base REF] [--paths PATH ...] [--dry-run] [--force]
  ci_tests.py matrix                        the PR matrix ci.yml runs, as `matrix=<json>`
  ci_tests.py matrix --include-soundness    the PR matrix plus RELEASE_ONLY_SHARDED shards
  ci_tests.py matrix --soundness-only       the audit shards and the rustc comparison
  ci_tests.py matrix --soundness-only IDS   only the audit shards with these numbers (1,4,7)
  ci_tests.py audit-summary DIR SHA IDS     count audit results on one commit (empty IDS: all)
  ci_tests.py kani-matrix [--base REF]      the crates with Kani harnesses, as `matrix=<json>`
  ci_tests.py miri-plan [--base REF]        which jobs of miri.yml run, as `run_<job>=<bool>`
  ci_tests.py build-linux-bins ARCHIVE      builds warpspec and its Linux test binaries once
  ci_tests.py plan cli                      lists CLI suites per shard and their recorded loads
  ci_tests.py plan windows-cli              lists what each Windows job runs of warpspec
  ci_tests.py plan windows-tlc              checks coverage of the full Windows TLC suite
  ci_tests.py run PART [K/N] [-- ARGS]      runs PART, with ARGS for libtest
  ci_tests.py run-all BIN [-- ARGS]         runs every test in a prebuilt libtest binary
  ci_tests.py script-tests                  runs the tests of scripts/, each class on its own
  ci_tests.py slice-plan [--base REF]       says whether the changes since REF need Rust and the product
  ci_tests.py slice --base REF              runs the tests the changed lines since REF reach
  ci_tests.py slice-units CRATE...          compiles the crates' unit tests as the slice does
  ci_tests.py fast-audit                    runs fixed soundness regressions
  ci_tests.py audit-matrix FILE             plans workers for the selected audit modules
  ci_tests.py affected-audit FILE [K/N]     runs the modules from select-audit (optionally sharded)
  ci_tests.py audit-modules NAME ... [K/N]  runs just the named audit modules
  ci_tests.py audit BASE                    selects and runs affected modules
  ci_tests.py touched-crates BASE           runs the unit tests of the packages changed since BASE
  ci_tests.py pre-push BASE                 checks the selection before running local checks
  ci_tests.py plan SUITE                    lists SUITE's shards and checks that they cover it

Append --full before any -- separator to allow a large local audit selection.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
from typing import NoReturn

from ci_impact import ACTION, CLI, XTASK, Claim, Everything, Target, Unclaimed, Untested, Workspace
from ci_slice import Slice, Suite, Tests, join, read_edit, slice_of

ROOT = Path(__file__).resolve().parent.parent
TIMINGS_PATH = ROOT / "scripts" / "ci_test_timings.json"
PLATFORM_SUITES_PATH = ROOT / "scripts" / "ci_platform_suites.json"

# warpspec suites sharded across PR CI jobs, and how many shards each runs in. With the rustc
# comparison off, check.rs takes 12 minutes on one thread and tlc.rs 1 on four
SHARDED = {"check": 3, "tlc": 1}

# Keep the full CI audit at 18 shards, including retries.
RELEASE_ONLY_SHARDED = {"soundness_audit": 18}

# Linux suites excluded from cli because they run in their own shards
ALL_SHARDED = {**SHARDED, **RELEASE_ONLY_SHARDED}

# jobs the suites outside every other group share. One job running them all ran past 90
# minutes on hosted runners
CLI_SHARDS = 4

# library crates whose tests run in their own job; `crates` runs every other one. One job running
# them all ran past 60 minutes on hosted runners, 38 of them in warpspec-gen. warpspec-lir's tests
# build the generator and compile what they emit
CRATE_JOBS = {"crates-gen": ("warpspec-gen",), "crates-lir": ("warpspec-lir",)}

# turns on the runs of the rustc backend beside the others, which cost more than all the rest.
# The jobs in RUSTC_SHARDS and the soundness audit are the only ones that set it
TEST_RUSTC = "WARPSPEC_TEST_RUSTC"
RUSTC_SHARDS = {"rustc-check": 4, "rustc-cli": 4, "rustc-tlc": 1, "rustc-cross_product": 1}

# The macOS and Windows jobs split tlc independently of the Linux ones. Its longest test takes 6
# minutes on Windows
WINDOWS_TLC_SHARDS = 3
MACOS_TLC_SHARDS = 2

# The suites a change that differs by system runs there. The full batch also runs the longer ones,
# the generator's tests that start the command line, and tlc.rs
PLATFORM_CORE = ("alias", "cache_doctor", "code_cache", "conform", "dfid", "metamorphic", "progress",
                 "schema", "seq_errors", "single_binary", "warm_traced_cache")
PLATFORM_SLOW = ("cache_eviction", "upgrade")
PLATFORM_GENERATED = ("io_replay", "parallel_cdot_count_parity", "pipeline_cli", "small_shapes_cli", "symmetry")
PLATFORM_CLI = (*PLATFORM_CORE, *PLATFORM_SLOW, *PLATFORM_GENERATED)
# The jobs they share, each of which builds warpspec: 10 minutes on Windows and 8 on macOS from a
# cold cache, and as long again for every further job
PLATFORM_SHARDS = {"macos": 2, "windows": 2}
# the unit tests of the command, among the names of its suites
UNIT_TESTS = "warpspec unit tests"
# the suites those systems compared with the rustc backend when that left pull requests.
# nightly-soundness.yml compares tlc on Windows, in the job windows-tlc
PLATFORM_COMPARED = ("alias", "conform", *PLATFORM_GENERATED, "progress", UNIT_TESTS)
PLATFORM_RUSTC = {"macos": (*PLATFORM_COMPARED, "tlc"), "windows": PLATFORM_COMPARED}


@dataclass(frozen=True)
class LinuxOnly:
    """Suites that run on a system without the rustc comparison they can make"""

    suites: tuple[str, ...]
    systems: tuple[str, ...]
    reason: str


LINUX_ONLY_RUSTC = (
    LinuxOnly(("dfid", "metamorphic", "schema", "seq_errors", "upgrade"), ("macos", "windows"),
              "only Linux compared them when the comparison left pull requests"),
)
PLATFORM_PARTS = {f"{system}-{part}" for system in PLATFORM_SHARDS for part in ("core", "cli", "generator", "rustc")}
SHARDED_PARTS = {
    **{suite: (suite, n) for suite, n in ALL_SHARDED.items()},
    "windows-tlc": ("tlc", WINDOWS_TLC_SHARDS),
    "macos-tlc": ("tlc", MACOS_TLC_SHARDS),
    "rustc-check": ("check", RUSTC_SHARDS["rustc-check"]),
    "rustc-tlc": ("tlc", RUSTC_SHARDS["rustc-tlc"]),
    "rustc-cross_product": ("cross_product", RUSTC_SHARDS["rustc-cross_product"]),
}

# What the name of a test, or of its module, ends in that runs only the rustc backend. With
# TEST_RUSTC off it would check nothing, so a job without it leaves the test out
ONLY_RUSTC = "_on_rustc"
# cross_product names a test for each backend, and its rustc cells took 10 of the suite's 13
# minutes. The job that compares them leaves out the cells of the others. Its tests named for no
# backend go through several, so both jobs run them
OTHER_CELLS = ("_on_jit", "_on_auto_cold")

# The parts that build nothing of the workspace themselves: they wait for build-linux and run its
# binaries, which WARPSPEC_PREBUILT_MANIFEST names. Every suite of warpspec is among them
PREBUILT_CONSUMER_PARTS = frozenset({"cli", "cache_eviction", "check", "tlc", "soundness_audit",
                                     "xtask"})

# xtask's suites that run TLC, which needs java and tla2tools.jar (fuzztla-nightly.yml runs them)
XTASK_NEEDS_TLC = {"trace_validate", "fuzz_diff"}

# the contract suites that take less than a few seconds, by package
RATCHETS = {"warpspec-gen": ("gpu_eligibility_ratchet", "refusal_neighbors"),
            "warpspec-interp": ("metamorphic_laws",)}

# what `xtask verify kept-tests` reads besides the tests and their manifests
KEPT_TESTS_DATA = ("results/kept-tests/", "results/tlc-suite/baseline.tsv", "specs/regress/manifest.json")

# what `xtask verify release-inventory` compares: the list, and the tests and times it is made of
INVENTORY_DATA = ("results/release-inventory.json", "tests/", "scripts/ci_test_timings.json")

# the jobs that hold a build to the previous release, and the line each has
KEPT_JOBS = {
    "kept-answers": r"^    uses: \./\.github/workflows/kept-answers\.yml\n    with:\n      scope: full$",
    "kept-answers-history": r'^ +xtask/target/ci-test/xtask verify kept-answers history --base "\$base"$',
    "kept-tests": r"^ +run: cargo run .*-- verify kept-tests check --release$",
}

# libtest options a shard may pass on, none of which changes which tests run; a filter,
# `--skip`, `--exact` or `--ignored` could swap a shard's tests for others of the same count
SHARD_FLAGS = {"--nocapture", "--show-output", "-q", "--quiet", "--report-time", "--shuffle"}
SHARD_OPTIONS = {"--test-threads", "--color", "--format", "--shuffle-seed", "-Z"}

# libtest threads per suite unless the caller names its own: check's tests each spawn rustc
# and warpspec, and even 2 at once (a wide frontier spilling beside another test)
# ran a 16 GB hosted runner out of memory (exit 143), so check runs one test at a time
# audit tests can each build an optimized host, so leave room for two
# builds on a 16 GB runner rather than starting one per CPU
SHARD_THREADS = {"check": 1, "soundness_audit": 2}
NO_IGNORED = ("soundness_audit", "tlc")

# unsharded CLI suites that run in their own parallel matrix job instead of inside `cli`
# (cache_eviction runs serially and pushed `cli` past 60 minutes on hosted runners)
CLI_JOBS = {"cache_eviction": ("cross_product", "cache_eviction", "upgrade")}
SEPARATE_CLI = {suite for suites in CLI_JOBS.values() for suite in suites}

# these integration binaries require a GPU and run separately in the GPU queue, on an NVIDIA
# GPU (`cargo test --locked --test cuda_matrix -- --ignored --test-threads=1`) and on Apple
# silicon (`cargo test --locked --test metal_matrix -- --ignored --test-threads=1`);
# the other suites run their tests without a GPU in the CPU jobs and their ignored ones in the
# queue, as docs/releasing.md lists them
GPU_ONLY_SUITES = {"cuda_matrix", "metal_matrix"}

# crates whose harnesses leave out the default features, which link the whole front end. Its 23
# harnesses prove two at a time, which Kani allows with terse output only. gpu stays serial: two of
# its proofs at a time leave 3 GB of a hosted runner, and four run out of memory
KANI_FLAGS = {"tableau": "--no-default-features --jobs 2 --output-format terse"}

# the crates whose proofs take longest, which start first: kani.yml runs three jobs at a time on a
# pull request, and a long one that started last would end the run late
KANI_LONGEST = {"gpu", "tableau"}

# what every proof and Miri run depends on beside the sources it builds: how cargo resolves and
# builds them, and the scripts that choose which run
PROOF_INPUTS = (".cargo/config.toml", "Cargo.lock", "Cargo.toml", "scripts/ci_impact.py", "scripts/ci_tests.py")

# unsharded CLI suites that spawn multiple concurrent cargo/rustc builds per test and OOM
# a 16 GB hosted runner (exit 143) at default parallelism; run one test at a time
SERIAL_CLI = {"cache_eviction"}

SUMMARY = re.compile(
    r"^test result: \w+\. (\d+) passed; (\d+) failed; (\d+) ignored; \d+ measured; "
    r"(\d+) filtered out"
)


def fail(message: str) -> NoReturn:
    print(f"ci_tests.py: {message}", file=sys.stderr)
    sys.exit(2)


def profile_args() -> list[str]:
    """Optional Cargo profile flags from WARPSPEC_CARGO_PROFILE (e.g. `ci-test`)."""
    profile = os.environ.get("WARPSPEC_CARGO_PROFILE", "").strip()
    return ["--profile", profile] if profile else []


def cargo(*args: str, capture: bool = False, env: dict[str, str] | None = None) -> str:
    """Runs cargo from the repository root; its stdout when `capture`"""
    command = ["cargo", *args]
    print("+ " + " ".join(command), file=sys.stderr, flush=True)
    result = subprocess.run(command, cwd=ROOT, check=True, env=env, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout or ""


@contextmanager
def every_command() -> Iterator[Callable[..., bool]]:
    """Runs each command it is given even after one fails, then fails with the first error"""
    errors: list[subprocess.CalledProcessError | SystemExit] = []

    def attempt(*args: object, run: Callable[..., object] | None = None, **options: object) -> bool:
        try:
            (run or cargo)(*args, **options)
        except (subprocess.CalledProcessError, SystemExit) as error:
            errors.append(error)
            return False
        return True

    yield attempt
    if errors:
        raise errors[0]


def keep_cache() -> None:
    """Every dependency is built, so let rust-cache save them even if a test fails. It reads this
    variable when the job ends, and saves nothing for a failed job without it"""
    if path := os.environ.get("GITHUB_ENV"):
        with Path(path).open("a") as variables:
            variables.write("CACHE_ON_FAILURE=true\n")


def build_then_test(attempt: Callable[..., bool], *commands: list[str]) -> None:
    """The `cargo test` commands, each built before the first one runs a test"""
    def unrun(args: list[str]) -> list[str]:
        return [*itertools.takewhile(lambda arg: arg != "--", args), "--no-run"]

    if all([attempt(*unrun(command)) for command in commands]):
        keep_cache()
    for command in commands:
        attempt(*command)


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


def validate_groups():
    """Refuses overlapping suite groups, duplicate CLI_JOBS entries, or non-positive shard counts"""
    sharded_overlap = set(SHARDED) & set(RELEASE_ONLY_SHARDED)
    if sharded_overlap:
        fail("suites in both SHARDED and RELEASE_ONLY_SHARDED: "
             + ", ".join(sorted(sharded_overlap)))
    seen_cli = set()
    dup_cli = set()
    for suites in CLI_JOBS.values():
        for suite in suites:
            if suite in seen_cli:
                dup_cli.add(suite)
            seen_cli.add(suite)
    if dup_cli:
        fail("suites duplicated across CLI_JOBS: " + ", ".join(sorted(dup_cli)))
    overlap = GPU_ONLY_SUITES & (set(ALL_SHARDED) | seen_cli | SERIAL_CLI)
    if overlap:
        fail("GPU suites assigned to CPU jobs: " + ", ".join(sorted(overlap)))
    separate_overlap = set(ALL_SHARDED) & SEPARATE_CLI
    if separate_overlap:
        fail("suites in both sharded groups and CLI_JOBS: "
             + ", ".join(sorted(separate_overlap)))
    crates = [crate for group in CRATE_JOBS.values() for crate in group]
    if len(set(crates)) != len(crates) or "warpspec" in crates:
        fail(f"CRATE_JOBS must name library crates once each, not {', '.join(crates)}")
    for suite, n in [*SHARDED_PARTS.values(), ("cli", CLI_SHARDS),
                     *RUSTC_SHARDS.items()]:
        if n < 1:
            fail(f"{suite} must have at least 1 shard, not {n}")


def workflow_jobs(source: str) -> dict[str, str]:
    """The text of each job"""
    blocks = re.split(r"^  ([\w-]+):$", source.split("\njobs:\n", 1)[-1], flags=re.M)
    return dict(zip(blocks[1::2], blocks[2::2]))


def validate_workflow(source):
    """Check the job dependencies in ci.yml's single-line needs lists."""
    jobs = workflow_jobs(source)
    if "GITHUB_EVENT_NAME" in source:
        fail("a step must follow the scope of the plan: a pull request can run the full batch")
    for step in re.split(r"^      - ", source, flags=re.M):
        commands = re.findall(r"^ +(cargo .+)$", step, re.M)
        tests = [c for c in commands if c.startswith("cargo test ")]
        if hiding := [c for c in tests if "--no-fail-fast" not in c]:
            fail(f"a failure must not hide later tests, so add --no-fail-fast: {hiding[0]}")
        if tests and len(commands) > 1 and "\n          set +e\n" not in step:
            fail(f"a failure must not hide later commands, so start with `set +e`: {commands[0]}")
    for line in source.splitlines():
        if re.search(r"--(?:skip|ignored)\b", line):
            fail(f"unexpected test exclusion: {line.strip()}")

    def needs(job):
        match = re.search(r"^    needs: (.+)$", jobs[job], re.M)
        return [v.strip() for v in match[1].strip("[]").split(",")] if match else []

    if not {"preflight", "ci-required"} <= jobs.keys():
        fail("missing preflight or ci-required")
    for job in jobs.keys() - {"preflight", "choose-runner", "ci-required"}:
        if "preflight" not in needs(job):
            fail(f"{job} must depend on preflight")
        if "    strategy:\n" in jobs[job] and "      fail-fast: false\n" not in jobs[job]:
            fail(f"{job} must let independent shards finish")
    expected = jobs.keys() - {"ci-required"}
    if sorted(needs("ci-required")) != sorted(expected):
        fail("ci-required must require every other job exactly once")
    required = jobs["ci-required"]
    check = f'length == {len(expected)} and all(.[]; .result == "success")'
    command = f"jq -e '{check}' <<< \"$RESULTS\""
    if "    if: always()\n" not in required or command not in map(str.strip, required.splitlines()):
        fail("ci-required must always check every job for success")
    if "ALLOW_FOCUSED_SKIP" in required:
        always_required = sorted(
            ["preflight", "script-tests", "choose-runner", "quick-gate", "failed-last", "lint", "test-plan",
             "audit-plan"]
        )
        for name in always_required:
            if f'"{name}"' not in required:
                fail(f"ci-required focused PR check must always require {name}")
        if f"length == {len(expected)} and (" not in required:
            fail(f"ci-required focused PR check must verify length == {len(expected)}")
        for name in expected - set(always_required):
            flag = re.search(r"needs\.test-plan\.outputs\.(run_\w+) == 'true'", jobs[name])
            if not flag or f'"{flag[1]}": "{name}"' not in required:
                fail(f"ci-required must compare {name} with what the plan asked for")
        if 'all(.[]; .result == "success" or .result == "skipped")' not in required:
            fail("ci-required focused PR check must reject failed or cancelled jobs")


def validate_audit(root: Path) -> None:
    """Check suites that prohibit ignored tests before compiling their binaries."""
    pattern = re.compile(r"#\s*!?\s*\[\s*(?:cfg_attr\s*\([^\]]*,\s*)?ignore\b")
    for suite in NO_IGNORED:
        sources = [root / f"{suite}.rs", *sorted((root / suite).rglob("*.rs"))]
        for path in sources:
            if not path.is_file():
                fail(f"missing test source {path}")
            if match := pattern.search(path.read_text()):
                line = match.string.count("\n", 0, match.start()) + 1
                fail(f"{path}:{line}: remove #[ignore] from {suite}")


@dataclass(frozen=True)
class Proof:
    """What one job of a proof workflow builds and runs, beside PROOF_INPUTS and its workflow"""
    packages: frozenset[str]
    scripts: frozenset[str] = frozenset()

    def reached(self, workspace: Workspace, workflow: str, changed: set[str]) -> bool:
        if changed & {*PROOF_INPUTS, *self.scripts, f".github/workflows/{workflow}"}:
            return True
        return any(owner.name in self.packages for path in changed if (owner := workspace.owner(path)))


def kani_crates(root: Path) -> list[str]:
    """The directories under crates/ with a Kani harness, each of which kani.yml must cover"""
    harness = re.compile(r"^\s*#\[kani::proof", re.M)
    found = {path.relative_to(root / "crates").parts[0]
             for path in (root / "crates").rglob("*.rs")
             if "target" not in path.relative_to(root).parts and harness.search(path.read_text())}
    if not found:
        fail("no Kani harnesses under crates/")
    return sorted(found)


def kani_proofs(workspace: Workspace) -> dict[str, Proof]:
    """The proof of each crate with a harness. Kani compiles the library, so no dev-dependency"""
    names = {package.root: name for name, package in workspace.packages.items()}
    return {crate: Proof(frozenset(workspace.built_from(
                names[f"crates/{crate}/"], tests=False,
                features="--no-default-features" not in KANI_FLAGS.get(crate, ""))))
            for crate in kani_crates(workspace.root)}


def miri_proofs(workspace: Workspace, workflow: str) -> dict[str, Proof]:
    """What each job of miri.yml builds, by the commands it holds"""
    from miri_tableau import MIRI

    roots = {package.root: name for name, package in workspace.packages.items()}
    found = {}
    for job, block in workflow_jobs(workflow).items():
        scripts = frozenset(re.findall(r"python3 (scripts/\S+\.py)", block))
        commands = [shlex.split(line) for line in re.findall(r"\bcargo miri test (.+)", block)]
        if "scripts/miri_tableau.py" in scripts:
            commands.append(list(MIRI))
        built: set[str] = set()
        for command in commands:
            given = dict(itertools.pairwise(command))
            name = given.get("-p") or roots[given["--manifest-path"].removesuffix("Cargo.toml")]
            built |= workspace.built_from(name, features="--no-default-features" not in command)
        if built:
            found[job] = Proof(frozenset(built), scripts)
    return found


def validate_proofs(workspace: Workspace, workflows: dict[str, str]) -> None:
    """A change to anything a proof or Miri run is built from starts its workflow, on a push and
    on a pull request"""
    miri = miri_proofs(workspace, workflows["miri.yml"])
    for name, proofs in (("kani.yml", kani_proofs(workspace)), ("miri.yml", miri)):
        needed = {f".github/workflows/{name}", *PROOF_INPUTS}
        for proof in proofs.values():
            needed |= proof.scripts | {f"{workspace.packages[package].root}**" for package in proof.packages}
        filters = re.findall(r"^    paths:\n((?:      - '.+'\n)+)", workflows[name], re.M)
        if len(filters) != 2:
            fail(f"{name} must list its paths for a push and for a pull request")
        for listed_paths in filters:
            given = set(re.findall(r"- '(.+)'", listed_paths))
            if missing := needed - given:
                fail(f"{name} must start on a change to {', '.join(sorted(missing))}")
            if idle := given - needed:
                fail(f"{name} starts on {', '.join(sorted(idle))}, which none of its jobs builds")
    jobs = workflow_jobs(workflows["miri.yml"])
    for job in miri:
        flag = miri_flag(job)
        if f"    if: needs.plan.outputs.{flag} == 'true'\n" not in jobs[job] \
                or f"      {flag}: ${{{{ steps.plan.outputs.{flag} }}}}\n" not in jobs["plan"]:
            fail(f"{job} in miri.yml must run when the plan sets {flag}")


def affected_kani_crates(root: Path, changed: set[str]) -> list[str]:
    """The crates whose proofs build something at the `changed` repository paths"""
    workspace = Workspace(root)
    return [crate for crate, proof in kani_proofs(workspace).items()
            if proof.reached(workspace, "kani.yml", changed)]


def changed_or_all(base: str) -> set[str]:
    """The paths changed since `base`, or one that reaches every proof when git cannot say"""
    try:
        return changed_since(base)
    except subprocess.CalledProcessError:
        return {"Cargo.toml"}


def miri_flag(job: str) -> str:
    return f"run_{job.removeprefix('miri-')}"


def miri_plan(root: Path, base: str | None = None) -> None:
    workspace = Workspace(root)
    changed = None if base is None else changed_or_all(base)
    for job, proof in miri_proofs(workspace, (root / ".github/workflows/miri.yml").read_text()).items():
        runs = changed is None or proof.reached(workspace, "miri.yml", changed)
        print(f"{miri_flag(job)}={str(runs).lower()}")


def kani_matrix(root: Path, base: str | None = None) -> None:
    import tomllib

    selected = kani_crates(root)
    if base is not None:
        selected = affected_kani_crates(root, changed_or_all(base))
    jobs = [{"package": tomllib.loads((root / "crates" / crate / "Cargo.toml").read_text())
             ["package"]["name"], "flags": KANI_FLAGS.get(crate, "")}
            for crate in sorted(selected, key=lambda crate: crate not in KANI_LONGEST)]
    print("matrix=" + json.dumps({"include": jobs}, separators=(",", ":")))


def validate_test_coverage(root: Path, ci_workflow: str) -> None:
    """Require every integration test target in warpspec, host and xtask to be assigned to CI."""
    warpspec_suites = {p.stem for p in (root / "tests").glob("*.rs")}
    configured = set(ALL_SHARDED) | SEPARATE_CLI | SERIAL_CLI | GPU_ONLY_SUITES
    missing_warpspec = sorted(configured - warpspec_suites)
    if missing_warpspec:
        fail(f"configured warpspec suites missing from tests/: {', '.join(missing_warpspec)}")

    xtask_suites = {p.stem for p in (root / "xtask/tests").glob("*.rs")}
    missing_xtask = sorted(XTASK_NEEDS_TLC - xtask_suites)
    if missing_xtask:
        fail(f"XTASK_NEEDS_TLC names missing suites: {', '.join(missing_xtask)}")

    host_block = workflow_jobs(ci_workflow).get("host", "")
    host_suites = sorted(p.stem for p in (root / "crates/host/tests").glob("*.rs"))
    runs = [line for line in re.findall(r"^ +(cargo test .+)$", host_block, re.M) if "--no-run" not in line]
    unrun_host = [s for s in host_suites
                  if not any(re.search(rf"--test\s+{re.escape(s)}\b", run) for run in runs)]
    if unrun_host:
        fail(f"crates/host/tests suites not run by ci.yml host job: {', '.join(unrun_host)}")


def validate():
    validate_groups()
    for suite in ("check", "cli", "rustc-check", "rustc-cli", "rustc-soundness_audit",
                  "rustc-tlc", "soundness_audit", "windows-tlc", "macos-cli", "windows-cli"):
        if not load_timings(suite):
            fail(f"missing timings for {suite}")
    validate_audit(ROOT / "tests")
    ci_workflow = (ROOT / ".github/workflows/ci.yml").read_text()
    validate_workflow(ci_workflow)
    validate_test_coverage(ROOT, ci_workflow)
    workflows = {p.name: p.read_text() for p in sorted((ROOT / ".github/workflows").glob("*.yml"))}
    validate_rustc(workspace_at(ROOT), workflows)
    validate_callers(workflows)
    validate_release_paths(workflows)
    validate_kept(workflows)
    validate_tlc_checks(workflows)
    validate_caches(workflows)
    validate_platforms(workspace_at(ROOT), ci_workflow, json.loads(PLATFORM_SUITES_PATH.read_text()))
    releasing = (ROOT / "docs/releasing.md").read_text()
    validate_metal(ci_workflow, releasing, metal_sources())
    validate_cuda(releasing, cuda_sources())
    validate_proofs(workspace_at(ROOT), workflows)


def cli_suites():
    """warpspec's integration suites, refusing any configured suite that no longer exists,
    whose tests would otherwise run nowhere"""
    validate_groups()
    suites = test_targets("warpspec")
    configured = set(ALL_SHARDED) | SEPARATE_CLI | SERIAL_CLI | GPU_ONLY_SUITES
    missing = sorted(configured - set(suites))
    if missing:
        fail("configured test groups name suites warpspec "
             f"does not have: {', '.join(missing)}")
    return suites


def audit_selection(ids):
    """Reject partial parses and duplicate requests before any shard starts."""
    total = RELEASE_ONLY_SHARDED["soundness_audit"]
    if not ids:
        return set(range(1, total + 1))
    selected = set()
    for field in ids.split(","):
        if not re.fullmatch(r"[1-9][0-9]?", field.strip()):
            fail(f"invalid audit shard {field!r}")
        index = int(field)
        if index > total or index in selected:
            fail(f"expected unique audit shards in 1..{total}, got {ids!r}")
        selected.add(index)
    return selected


def audit_summary(directory, sha, ids):
    """Count only unique, current-revision results. A retry cannot certify other shards."""
    total = RELEASE_ONLY_SHARDED["soundness_audit"]
    selected = audit_selection(ids)
    passed, failed = set(), set()
    invalid = False
    by_name = {f"{i}/{total}": i for i in selected}
    # download-artifact can unpack a single receipt directly into the destination
    root = Path(directory)
    for path in [*root.glob("result"), *root.glob("audit-result-*/result")]:
        fields = path.read_text().split()
        if len(fields) != 3 or fields[0] != sha or fields[2] not in ("success", "failure"):
            invalid = True
            continue
        index = by_name.get(fields[1])
        if index is None or index in passed or index in failed:
            invalid = True
            continue
        (passed if fields[2] == "success" else failed).add(index)
    missing = set(range(1, total + 1)) - passed - failed
    print(f"Audit {sha}: expected {total}, completed {len(passed)}, failed {len(failed)}, "
          f"missing {len(missing)}. Requested {len(selected)}. "
          f"Failed: {sorted(failed)}. Missing: {sorted(missing)}.")
    if invalid or failed or selected & missing:
        fail("invalid, failed or missing audit results")


def check_jobs(parts):
    seen = set()
    for job in parts:
        key = job["part"], job.get("shard", "")
        if key in seen:
            fail(f"duplicate job for {job['name']}")
        seen.add(key)


def linux_matrix(include_soundness=False, soundness_only=False, ids=""):
    validate_groups()
    parts = []
    if not soundness_only:
        # each cache key is saved by one job only: the crate jobs restore what `crates` saves.
        # Runners take the jobs in this order, so the longest come first
        for part in [*CRATE_JOBS, "crates"]:
            parts.append({"name": part, "part": part, "shard": "",
                          "cache": "crates", "save": part == "crates"})
        for k in range(1, CLI_SHARDS + 1):
            shard = f"{k}/{CLI_SHARDS}"
            parts.append({"name": f"cli {shard}", "part": "cli", "shard": shard,
                          "cache": "", "save": False})
        parts.append({"name": "xtask", "part": "xtask", "shard": "",
                      "cache": "xtask", "save": True})
        shards_of = {suite: [{"name": f"{suite} {k}/{n}", "part": suite, "shard": f"{k}/{n}",
                              "cache": "", "save": False} for k in range(1, n + 1)]
                     for suite, n in SHARDED.items()}
        parts += shards_of["check"]
        for suite in sorted(CLI_JOBS):
            parts.append({"name": suite, "part": suite, "shard": "",
                          "cache": "", "save": False})
        parts += shards_of["tlc"]
    if include_soundness or soundness_only:
        selected = audit_selection(ids)
        for suite, n in RELEASE_ONLY_SHARDED.items():
            for k in range(1, n + 1):
                if suite == "soundness_audit" and k not in selected:
                    continue
                parts.append({"name": f"{suite} {k}/{n}", "part": suite, "shard": f"{k}/{n}",
                              "cache": "", "save": False})
    if soundness_only and not ids.strip():
        for part, n in RUSTC_SHARDS.items():
            for k in range(1, n + 1):
                parts.append({"name": f"{part} {k}/{n}", "part": part, "shard": f"{k}/{n}",
                              "cache": "", "save": False})
    check_jobs(parts)
    return parts


def matrix(include_soundness=False, soundness_only=False, ids=""):
    parts = linux_matrix(include_soundness, soundness_only, ids)
    print("matrix=" + json.dumps({"include": parts}, separators=(",", ":")))


def platform_jobs(system: str) -> list[dict[str, object]]:
    """The full batch's jobs on hosted macOS or Windows, longest first"""
    validate_groups()
    n = PLATFORM_SHARDS[system]
    jobs = [{"name": f"cli {k}/{n}", "part": "cli", "shard": f"{k}/{n}", "cache": system, "save": k == 1}
            for k in range(1, n + 1)]
    jobs.append({"name": "generator", "part": "generator", "shard": "",
                 "cache": f"{system}-generator", "save": True})
    if system == "macos":
        jobs.append(METAL_JOB)
    check_jobs(jobs)
    return jobs


def core_job(system: str) -> dict[str, object]:
    """The one job a focused plan runs for code that differs by system"""
    return {"name": "core", "part": "core", "shard": "", "cache": system, "save": True}


METAL_JOB = {"name": "metal-build", "part": "metal", "shard": "", "cache": "macos", "save": False}

# the suites whose tests need more than one shard of the package they belong to. A change that only
# links into warpspec runs the first shard of each, and the full batch runs the rest
SAMPLED = ("cli", "check", "tlc")

METAL = "warpspec-metal"
HOST = "warpspec-host"


def unplanned_targets() -> set[Target]:
    """Targets no job in the test matrices holds, each of which runs elsewhere"""
    return {
        # audit-plan selects their modules and the soundness job runs them
        *(Target(CLI, suite) for suite in RELEASE_ONLY_SHARDED),
        # the GPU queue runs these
        *(Target(CLI, suite) for suite in GPU_ONLY_SUITES),
        # fuzztla-nightly.yml and the release record run these
        *(Target(XTASK, suite) for suite in XTASK_NEEDS_TLC),
    }


def part_targets(workspace: Workspace, part: str, shard: str) -> set[Target]:
    """The test targets a job of the Linux matrix runs"""
    def packages(names):
        return {t for name in names for t in workspace.own_targets(workspace.packages[name])}

    if part == "crates":
        elsewhere = {CLI, *(crate for group in CRATE_JOBS.values() for crate in group)}
        return packages(p.name for p in workspace.packages.values()
                        if p.member and p.name not in elsewhere)
    if part in CRATE_JOBS:
        return packages(CRATE_JOBS[part])
    if part == "xtask":
        # every job fetches the corpus, and this one covers the tool that does
        tools = (p.name for p in workspace.packages.values() if p.root.startswith("xtask/"))
        return packages(tools) - unplanned_targets()
    if part == "cli":
        k = parse_shard(part, shard, CLI_SHARDS)
        suites = cli_shards(sorted(workspace.packages[CLI].suites))[k - 1]
        return {Target(CLI, s) for s in suites} | ({Target(CLI, None)} if k == 1 else set())
    if part == "rustc-cli":
        k = parse_shard(part, shard, RUSTC_SHARDS[part])
        return {command_target(s) for s in rustc_cli_shards(workspace)[k - 1]}
    suites = CLI_JOBS.get(part) or (SHARDED_PARTS[part][0],)
    return {Target(CLI, suite) for suite in suites}


def command_target(suite: str) -> Target:
    """The target of a suite of the command, or of its unit tests"""
    return Target(CLI, None if suite == UNIT_TESTS else suite)


def rustc_cli_shards(workspace: Workspace) -> list[list[str]]:
    """The suites outside the sharded ones, and the unit tests, that compare with the rustc backend"""
    suites = sorted(target.suite or UNIT_TESTS for target in workspace.gated_by(TEST_RUSTC)
                    if target.package == CLI
                    and target.suite not in {*GPU_ONLY_SUITES, *(s for s, _ in SHARDED_PARTS.values())})
    return shards(suites, RUSTC_SHARDS["rustc-cli"], load_timings("rustc-cli"))


def validate_rustc(workspace: Workspace, workflows: dict[str, str]) -> None:
    """Every suite that can compare with the rustc backend does, on a schedule and at a release"""
    home = "soundness-audit.yml"
    audit = workflows[home]
    if not re.search(rf'^env:\n(?:  .+\n)*  {TEST_RUSTC}: "1"$', audit, re.M):
        fail(f"{home} must set {TEST_RUSTC} for all its jobs")
    if "ci_tests.py matrix --soundness-only" not in audit:
        fail(f"{home} must run the jobs of `matrix --soundness-only`")
    jobs = linux_matrix(soundness_only=True)
    expected = {f"{part} {k}/{n}" for part, n in {**RELEASE_ONLY_SHARDED, **RUSTC_SHARDS}.items()
                for k in range(1, n + 1)}
    if absent := expected - {f"{job['part']} {job['shard']}" for job in jobs}:
        fail(f"{home} lacks the jobs {', '.join(sorted(absent))}")
    covered = {target for job in jobs
               for target in part_targets(workspace, job["part"], job["shard"])}
    if missing := workspace.gated_by(TEST_RUSTC) - covered:
        names = sorted(f"{t.package}/{t.suite or 'unit tests'}" for t in missing)
        fail(f"no job in {home} compares with the rustc backend in {', '.join(names)}")
    callers = {name for name, text in workflows.items()
               if f"uses: ./.github/workflows/{home}" in text}
    if "release.yml" not in callers:
        fail(f"release.yml must call {home}")
    if not any(re.search(r"^  schedule:$", workflows[name], re.M) for name in callers):
        fail(f"no scheduled workflow calls {home}")
    validate_platform_rustc(workspace, workflows)


def workflow_job(workflow: str, name: str) -> str:
    """The text of a job, empty when the workflow has none of that name"""
    found = re.search(rf"^  {re.escape(name)}:\n((?:(?:    .*)?\n| *#.*\n)*)", workflow.partition("\njobs:\n")[2], re.M)
    return found[1] if found else ""


def called_workflows(text: str) -> set[str]:
    """The reusable workflows the jobs of a workflow call"""
    return set(re.findall(r"^    uses: \./\.github/workflows/(\S+)$", text, re.M))


def validate_callers(workflows: dict[str, str]) -> None:
    """A reusable workflow that no job calls runs nothing, whatever the documents say of it"""
    called = {name for text in workflows.values() for name in called_workflows(text)}
    reusable = {name for name, text in workflows.items() if re.search(r"^  workflow_call:", text, re.M)}
    if idle := reusable - called:
        fail(f"no workflow calls {', '.join(sorted(idle))}")


def validate_release_paths(workflows: dict[str, str]) -> None:
    """A pull request that changes a workflow a release runs starts release.yml, where GitHub
    refuses a call that no longer fits"""
    reached, waiting = set(), ["release.yml"]
    while waiting:
        if (name := waiting.pop()) not in reached:
            reached.add(name)
            waiting += called_workflows(workflows[name])
    paths = re.search(r"^  pull_request:\n(?:    .*\n)*?    paths:\n((?:      .*\n)+)", workflows["release.yml"], re.M)
    given = set(re.findall(r"^ +- \.github/workflows/(\S+)$", paths[1], re.M)) if paths else set()
    if missing := reached - given:
        fail(f"a pull request must start release.yml on a change to {', '.join(sorted(missing))}")


SAVES_CACHE = (r"github\.event_name == 'pull_request' \|\| github\.ref == 'refs/heads/master'",
               r"github\.ref == 'refs/heads/master'")


def validate_caches(workflows: dict[str, str]) -> None:
    """Only pull requests and master save a cache. GitHub keeps 10 GB for the repository, and what
    another branch or a tag saves pushes out the caches every run starts from"""
    allowed = "|".join(rf"(?:[^|]+ && )?\({c}\)|{c}" for c in SAVES_CACHE)
    allowed += rf"|[^|]+ && {SAVES_CACHE[1]}"
    for name, text in workflows.items():
        for step in re.split(r"^ +- (?=\w+:)", text, flags=re.M):
            used = re.search(r"^ *uses: (Swatinem/rust-cache|actions/cache(?:/save)?)@", step, re.M)
            if not used:
                continue
            if used[1] == "actions/cache":
                fail(f"{name} must restore and save in two steps, as actions/cache saves for every branch")
            key = "save-if" if used[1] == "Swatinem/rust-cache" else "if"
            given = re.search(rf"^ *{key}: (.+)$", step, re.M)
            condition = re.sub(r"^\$\{\{ | \}\}$", "", given[1]) if given else ""
            if not re.fullmatch(allowed, condition) and (key, condition) != ("save-if", "false"):
                fail(f"{name} saves a cache for other branches than pull requests and master: "
                     f"{used[1]} needs `{key}: ${{{{ github.event_name == 'pull_request' "
                     "|| github.ref == 'refs/heads/master' }}`")


def validate_kept(workflows: dict[str, str]) -> None:
    """The checks against the previous release run nightly, and a release needs each to succeed"""
    for name in ("nightly-soundness.yml", "release.yml"):
        for job, command in KEPT_JOBS.items():
            text = workflow_job(workflows[name], job)
            if not re.search(command, text, re.M) or "continue-on-error" in text:
                fail(f"{name} needs a job {job} that can fail and has {command}")
    gate = workflow_job(workflows["release.yml"], "release-record").partition("    runs-on:")[0]
    needs, _, condition = gate.partition("    if:")
    for job in ("soundness-audit", *KEPT_JOBS):
        if not re.search(rf"[\[ ]{job}[,\]]", needs) or f"needs.{job}.result == 'success'" not in condition:
            fail(f"release-record must need the success of {job}")


def validate_tlc_checks(workflows: dict[str, str]) -> None:
    """Every TLC-backed xtask suite and formal/check-models.sh runs nightly and can fail the run"""
    nightly = workflows["fuzztla-nightly.yml"]
    jobs = workflow_jobs(nightly)
    prepare = jobs.get("prepare", "")
    if not prepare:
        fail("fuzztla-nightly.yml needs a prepare job")
    prepare_code = "\n".join(line for line in prepare.splitlines()
                             if not line.lstrip().startswith("#"))
    for suite in sorted(XTASK_NEEDS_TLC):
        built = re.search(rf"--test\s+{re.escape(suite)}\b", prepare_code)
        packaged = (re.search(rf"\bfor\s+\w+\s+in\b[^\n]*\b{re.escape(suite)}\b", prepare_code)
                    or re.search(rf'cp\s+[^\n]*"\$RUNNER_TEMP/tools/{re.escape(suite)}"', prepare_code))
        if not built or not packaged:
            fail(f"fuzztla-nightly.yml prepare must build and package xtask suite {suite}")

    unconditional_steps: list[str] = []
    for name, body in jobs.items():
        if name == "prepare":
            continue
        header, _, steps_body = body.partition("    steps:\n")
        if ("continue-on-error" in header or not re.search(r"^    needs:.*\bprepare\b", header, re.M)
                or re.search(r"^    if:", header, re.M)):
            continue
        for step in re.split(r"^ +- (?=\w+:)", steps_body, flags=re.M):
            if not step.strip() or re.search(r"^(?: {8})?if:", step, re.M) or "continue-on-error" in step:
                continue
            code = "\n".join(line for line in step.splitlines()
                             if not line.lstrip().startswith("#"))
            unconditional_steps.append(code)

    def has_step(pattern: str) -> bool:
        return any(re.search(pattern, step, re.M) for step in unconditional_steps)

    for suite in sorted(XTASK_NEEDS_TLC):
        if suite == "trace_validate":
            pattern = (r'^ +python3 scripts/ci_tests\.py run-all "\$[^"]+/trace_validate"'
                       r' -- --include-ignored$')
        else:
            pattern = rf'^ +"\$[^"]+/{re.escape(suite)}"$'
        if not has_step(pattern):
            fail(f"fuzztla-nightly.yml needs an unconditional job that can fail and runs {suite}")

    if not has_step(r"^ +formal/check-models\.sh$"):
        fail("fuzztla-nightly.yml needs an unconditional job that can fail and runs formal/check-models.sh")

    caller = workflow_job(workflows["nightly-soundness.yml"], "fuzz")
    if "uses: ./.github/workflows/fuzztla-nightly.yml" not in caller \
            or "continue-on-error" in caller \
            or not re.search(r"^  schedule:\n(?: +#.*\n)* +- cron:", workflows["nightly-soundness.yml"], re.M):
        fail("nightly-soundness.yml must run fuzztla-nightly.yml nightly without continue-on-error")


def platform_targets(workspace: Workspace, system: str) -> set[Target]:
    """Every target the full batch runs on a system"""
    libraries = ("warpspec-gen", "warpspec-cachefile", *(("warpspec-metal",) if system == "macos" else ()))
    return {Target(CLI, None), *(Target(CLI, suite) for suite in (*PLATFORM_CLI, "tlc")),
            *(target for name in libraries for target in workspace.own_targets(workspace.packages[name]))}


def compared_on(workflows: dict[str, str], system: str) -> set[Target]:
    """The targets a job compares with the rustc backend on a system other than Linux"""
    job = workflow_job(workflows["soundness-audit.yml"], "platform-rustc")
    suites = set()
    if f"part: {system}-rustc," in job and re.search(r'^ +python3 scripts/ci_tests\.py run "\$PART"$', job, re.M):
        suites |= set(PLATFORM_RUSTC[system])
    nightly = workflow_job(workflows["nightly-soundness.yml"], "windows-tlc")
    if system == "windows" and f'{TEST_RUSTC}: "1"' in nightly \
            and re.search(r"^ +cargo test .*-p warpspec --test tlc$", nightly, re.M):
        suites.add("tlc")
    return {command_target(suite) for suite in suites}


def validate_platform_rustc(workspace: Workspace, workflows: dict[str, str]) -> None:
    """A suite that can compare with the rustc backend does on every system that runs it, or says why not"""
    for system in PLATFORM_SHARDS:
        gated = workspace.gated_by(TEST_RUSTC) & platform_targets(workspace, system)
        compared = compared_on(workflows, system)
        excused = {Target(CLI, suite) for row in LINUX_ONLY_RUSTC if system in row.systems for suite in row.suites}
        for targets, message in (
            (gated - compared - excused, "no job there compares with the rustc backend in"),
            (excused - gated | excused & compared, "LINUX_ONLY_RUSTC excuses without need"),
            (compared - gated, "a job compares with the rustc backend in suites that cannot:"),
        ):
            if targets:
                names = sorted(f"{t.package}/{t.suite or 'unit tests'}" for t in targets)
                fail(f"{system}: {message} {', '.join(names)}")


def platform_suites(workspace: Workspace, workflow: str, system: str) -> set[str]:
    """The suites, as package/suite, that the hosted macOS or Windows jobs run in the full batch"""
    blocks = re.split(r"^  ([\w-]+):$", workflow, flags=re.M)
    if f'ci_tests.py run "{system}-$PART" $SHARD' not in blocks[blocks.index(system) + 1]:
        fail(f"ci.yml's {system} job must run its part of `ci_tests.py run`")
    found = set()
    for job in platform_jobs(system):
        # no hosted runner has the GPU the Metal tests need, so this job only builds them
        if job == METAL_JOB:
            continue
        for command in platform_commands(system, str(job["part"]), str(job["shard"])):
            found |= {f"{package}/{suite}" for package in command.packages
                      for suite in workspace.packages[package].suites
                      if not command.targets or suite in command.targets}
    return found


def metal_sources() -> dict[str, str]:
    """The test code that runs only where there is a Metal build"""
    paths = [*(ROOT / "crates/metal").rglob("*.rs"), *(ROOT / "tests").glob("metal_matrix/*.rs"),
             ROOT / "tests/metal_matrix.rs", ROOT / "tests/metal_package.rs"]
    texts = {str(path.relative_to(ROOT)): path.read_text() for path in sorted(paths)}
    check = (ROOT / "tests/check.rs").read_text()
    return texts | {"tests/check.rs": re.search(r"^mod metal \{\n.*?^\}$", check, re.M | re.S)[0]}


def gpu_runs(releasing: str, system: str) -> list[str]:
    """The test commands of the section of docs/releasing.md on the run with `system`'s GPU"""
    section = re.search(rf"^### Run the {system} tests .*?(?=^### )", releasing, re.M | re.S)
    return re.findall(r"^  ((?:\w+=\w+ )?cargo test .*)$", section[0], re.M) if section else []


# a device that is not demanded, or a message that the test was skipped
QUIET_METAL = (r"Gpu::new\(\)(?!\?|\s*\.(?:(?:expect|unwrap|map_err)\(|unwrap_or_else\(\|e\| panic!))"
               r"|eprintln!\(\s*\"skipp")


def validate_metal(workflow: str, releasing: str, sources: dict[str, str]) -> None:
    """A Metal test that did not run never shows as passed"""
    steps = re.split(r"^      - ", workflow_job(workflow, "macos"), flags=re.M)
    runs = []
    for step in steps:
        tests = [line for line in re.findall(r"^ +(cargo test .*)$", step, re.M) if " --no-run " not in line]
        if tests and "runner.environment == 'self-hosted'" not in step:
            fail("ci.yml runs Metal tests on a hosted Mac, whose GPU the Metal backend refuses")
        runs += tests
    if not runs or runs != gpu_runs(releasing, "Metal"):
        fail("docs/releasing.md and ci.yml's macos job must list the same Metal tests")
    for path, text in sources.items():
        if re.search(QUIET_METAL, text):
            fail(f"{path}: a Metal test without a GPU has to fail, not skip")


def cuda_sources() -> dict[str, str]:
    """The Rust code that holds or helps the tests of CUDA, NVRTC and ptxas"""
    roots = ("tests", "crates/cuda", "crates/ptx")
    return {str(path.relative_to(ROOT)): path.read_text()
            for root in roots for path in sorted((ROOT / root).rglob("*.rs"))}


# CUDA's driver, NVRTC or ptxas looked for and not demanded, or a message that they are missing
QUIET_CUDA = (r"(?:Driver::load\(\)|Nvrtc::load\(\)|Nvrtc::for_device\([^()]*\)|\bptxas\(\)(?! ->|;))"
              r"(?:\s*\.and_then\((?:[^()]|\([^()]*\))*\))?+"
              r"(?!\?|\s*\.(?:(?:expect|unwrap|map_err)\(|unwrap_or_else\(\|e\| panic!))"
              r"|if [^{}]*\"gpu_unavailable\""
              r"|eprintln!\(\s*\"(?:skipp|no )[^\"]*(?:NVRTC|CUDA|GPU|ptxas|\{e)")
IGNORED_CUDA = r"#\[ignore = \"needs (?:a GPU|an NVIDIA GPU|NVRTC|ptxas)\b"


def validate_cuda(releasing: str, sources: dict[str, str]) -> None:
    """A test of CUDA, NVRTC or ptxas that did not run never shows as passed"""
    listed = set()
    for command in gpu_runs(releasing, "CUDA"):
        selection, _, arguments = command.partition(" -- ")
        if arguments not in ("--ignored", "--ignored --test-threads=1"):
            fail(f"docs/releasing.md: `{command}` has to run every ignored test")
        package = re.search(r" -p (\S+)", selection)[1]
        listed |= {(package, suite or "--lib")
                   for suite in re.findall(r" --test (\w+)| --lib", selection)}
    held = set()
    for path, text in sources.items():
        if re.search(QUIET_CUDA, text):
            fail(f"{path}: a test without CUDA's driver, NVRTC or ptxas has to fail, not skip")
        if re.search(IGNORED_CUDA, text):
            crate, suite = re.fullmatch(r"(?:crates/(\w+)/)?(?:tests/(\w+)|src/).*\.rs", path).groups()
            held.add((f"{CLI}-{crate}" if crate else CLI, suite or "--lib"))
    if held != listed:
        odd = ", ".join(" ".join(pair) for pair in sorted(held ^ listed))
        fail(f"docs/releasing.md must run the ignored CUDA tests where they are: {odd}")


def validate_platforms(workspace: Workspace, workflow: str, recorded: dict[str, list[str]]) -> None:
    """A suite that ran on macOS or Windows still does, in the package that holds it now"""
    path = PLATFORM_SUITES_PATH.relative_to(ROOT)
    for job in ("macos", "windows"):
        runs = platform_suites(workspace, workflow, job)
        if lost := sorted(set(recorded[job]) - runs):
            fail(f"{path} says these ran on {job}, and no job runs them there now: {', '.join(lost)}")
        if new := sorted(runs - set(recorded[job])):
            fail(f"add the {job} suites to {path}, so that they stay: {', '.join(new)}")


def _split_linux_matrix(linux_parts: list[dict[str, object]]) -> tuple[list[dict[str, object]], list[dict[str, object]]]:
    direct = [j for j in linux_parts if j["part"] not in PREBUILT_CONSUMER_PARTS]
    prebuilt = [j for j in linux_parts if j["part"] in PREBUILT_CONSUMER_PARTS]
    return direct, prebuilt


@cache
def workspace_at(root: Path) -> Workspace:
    """The checkout's packages and sources, read once per process"""
    return Workspace(root)


def combined_claim(workspace: Workspace, changed: set[str]) -> Claim | None:
    """What all of `changed` reaches together, or None when every job must run"""
    claims = [workspace.claim(path) for path in sorted(changed)]
    for found in claims:
        if isinstance(found, Everything | Unclaimed):
            print(f"full plan: {found.reason}", file=sys.stderr)
            return None
    found = [c for c in claims if isinstance(c, Claim)]
    return Claim(frozenset().union(*(c.whole for c in found)),
                 frozenset().union(*(c.linked for c in found))) if changed else None


def pr_plan(changed: set[str], *, full_batch: bool = False, include_soundness: bool = False) -> dict[str, object]:
    """The jobs `changed` can fail, or every job for a full batch or a path that reaches them all"""
    validate_groups()
    workspace = workspace_at(ROOT)
    claim = None if full_batch or include_soundness else combined_claim(workspace, changed)
    if claim is None:
        return plan_jobs("full", linux_matrix(include_soundness=include_soundness),
                         macos=platform_jobs("macos"), windows=platform_jobs("windows"), host=True, action=True)
    return focused_plan(workspace, claim, soundness=needs_soundness(workspace, changed, claim))


def metal_build(workspace: Workspace) -> frozenset[Target]:
    """The test targets METAL_JOB builds, some of whose code no other job compiles"""
    return workspace.built_by(workflow_job((workspace.root / ".github/workflows/ci.yml").read_text(), "macos"))


def needs_soundness(workspace: Workspace, changed: set[str], claim: Claim) -> bool:
    """Whether select-audit can pick a module, or a test the release inventory lists can change"""
    return bool(claim.whole or claim.linked) or any(map(workspace.audited, changed))


def focused_plan(workspace: Workspace, claim: Claim, *, soundness: bool = True) -> dict[str, object]:
    """The jobs that hold a changed test, and those that build against a changed package"""
    whole, linked = claim.whole, claim.linked
    touched = {target.package for target in whole if target.suite is None}

    linux_parts = []
    covered = unplanned_targets()
    for job in linux_matrix():
        targets = part_targets(workspace, job["part"], job["shard"])
        covered |= targets
        sampled = job["part"] in SAMPLED and job["shard"].startswith("1/") and CLI in linked
        links = any(t.package in linked and t.package != CLI for t in targets)
        if targets & whole or sampled or links:
            linux_parts.append(job)
    if stray := {t for t in whole if t.package not in {ACTION, HOST}} - covered:
        fail(f"no job runs {sorted(f'{t.package}/{t.suite}' for t in stray)}")

    core = {Target(CLI, suite) for suite in PLATFORM_CORE}
    # a package that picks code by operating system can fail on one of them alone
    ported = {name for name in touched & workspace.packages.keys()
              if (name == CLI or CLI in workspace.dependents[name])
              and workspace.platform_specific(workspace.packages[name])}
    macos = [METAL_JOB] if metal_build(workspace) & whole else []
    if ported or core & whole:
        macos.append(core_job("macos"))
    return plan_jobs(
        "focused", linux_parts, macos=macos,
        windows=[core_job("windows")] if ported - {METAL} or core & whole else [],
        host=HOST in linked or any(target.package == HOST for target in whole),
        action=any(target.package == ACTION for target in whole),
        soundness=soundness)


def plan_jobs(scope: str, linux: list[dict[str, object]], *, macos: list[dict[str, object]],
              windows: list[dict[str, object]], host: bool, action: bool,
              soundness: bool = True) -> dict[str, object]:
    direct, prebuilt = _split_linux_matrix(linux)
    return {
        "scope": scope,
        "matrix": {"include": linux},
        "direct_matrix": {"include": direct},
        "prebuilt_matrix": {"include": prebuilt},
        "macos_matrix": macos,
        "windows_matrix": windows,
        "run_tests": bool(direct),
        "run_tests_prebuilt": bool(prebuilt),
        # the soundness job runs the tests and lists the inventory of this build too
        "run_build_linux": bool(prebuilt) or soundness,
        "run_soundness": soundness,
        "run_host": host,
        "run_macos": bool(macos),
        "run_windows": bool(windows),
        "run_action": action,
    }


def emit_pr_plan(base: str | None = None, *, full_batch: bool = False, include_soundness: bool = False) -> None:
    changed: set[str] = set()
    if not full_batch and base is not None:
        try:
            changed = changed_since(base)
        except subprocess.CalledProcessError:
            full_batch = True
    plan_data = pr_plan(changed, full_batch=full_batch, include_soundness=include_soundness)
    for key, value in plan_data.items():
        text = value if isinstance(value, str) else json.dumps(value, separators=(",", ":"))
        print(f"{key}={text}")


def ratchet_checks(claim: Claim | None) -> Iterator[Check]:
    """The sub-second contract suites of the packages a change builds into, all without a claim

    They share one command, since cargo gives shared dependencies the features of the packages it
    builds together: a command for each package would compile most of the workspace again.
    """
    suites = {package: names for package, names in RATCHETS.items()
              if claim is None or package in claim.linked or Target(package, None) in claim.whole}
    if suites:
        yield Check("ratchets", ", ".join(f"crates/{package.removeprefix('warpspec-')}" for package in suites), (
            "cargo", "test", "--locked", "--no-fail-fast", *profile_args(),
            *(arg for package in suites for arg in ("-p", package)),
            *(arg for names in suites.values() for suite in names for arg in ("--test", suite))))


def quick_checks(workspace: Workspace, changed: set[str]) -> Iterator[Check]:
    """The unit tests of every changed crate, in one build, then the ratchets"""
    owners = {owner.name: owner for path in changed if not path.endswith(".md")
              if (owner := workspace.owner(path))}
    if any(owner.root.startswith("xtask/") for owner in owners.values()):
        yield Check("xtask-lib", "xtask/", (
            "cargo", "test", "--locked", *profile_args(), "--manifest-path", "xtask/Cargo.toml", "--lib"))
    # the host job runs crates/host, which builds outside the workspace
    libraries = sorted(name for name, owner in owners.items() if owner.member and owner.library)
    if libraries:
        yield Check("crate-libs", ", ".join(owners[name].root for name in libraries), (
            "cargo", "test", "--locked", "--no-fail-fast", *profile_args(),
            *(arg for name in libraries for arg in ("-p", name)), "--lib"))
    yield from ratchet_checks(combined_claim(workspace, changed))


def quick_pr(base: str | None = None) -> None:
    """Fast PR front gate: changed crates' unit tests + sub-second contract ratchets."""
    started = time.monotonic()
    changed: set[str] = set()
    if base:
        try:
            changed = changed_since(base)
        except subprocess.CalledProcessError:
            changed = {"Cargo.toml"}
    checks = list(quick_checks(workspace_at(ROOT), changed))
    if not checks:
        print(f"quick-pr: no affected Rust crates (0 checks in {time.monotonic() - started:.2f}s)")
        return
    if not run_checks(checks):
        sys.exit(1)
    print(f"quick-pr: passed {len(checks)} checks in {time.monotonic() - started:.2f}s")


@contextmanager
def private_target() -> Iterator[Path]:
    """Reuse one warm target only while holding its lock through the last test."""
    parent = ROOT / "target"
    if shared := os.environ.get("CARGO_TARGET_DIR"):
        tree = hashlib.sha256(os.fsencode(ROOT)).hexdigest()[:16]
        parent = Path(shared).resolve() / f"warpspec-{tree}"
    parent.mkdir(parents=True, exist_ok=True)
    if os.name == "posix":
        import fcntl

        with (parent / "local-tests.lock").open("a") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                pass
            else:
                target = parent / "local-tests"
                target.mkdir(exist_ok=True)
                yield target
                return
    with tempfile.TemporaryDirectory(prefix="tests-", dir=parent) as temporary:
        yield Path(temporary)


@contextmanager
def local_build(*, local: bool = False) -> Iterator[None]:
    """Keep the CLI embedded by CARGO_BIN_EXE_warpspec private until tests exit."""
    if not local and os.environ.get("GITHUB_ACTIONS") == "true":
        # The workflows already give each job its own checkout and cache.
        yield
        return
    with private_target() as target:
        paths = {"CARGO_TARGET_DIR": str(target), "CARGO_BUILD_BUILD_DIR": str(target),
                 "WARPSPEC_TEST_CACHE_DIR": str(target / "cli-test-cache")}
        previous = {key: os.environ.get(key) for key in paths}
        os.environ.update(paths)
        try:
            yield
        finally:
            for key, value in previous.items():
                if value is None:
                    del os.environ[key]
                else:
                    os.environ[key] = value


@dataclass(frozen=True)
class TestBinary:
    suite: str
    executable: Path
    names: list[str]


def head_commit() -> str:
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


# The suites link the same code, so a window that spans several of the 170 MB binaries halves the
# archive. Unpacking has to allow the same window
ARCHIVE_WINDOW = "--long=30"


def build_linux_bins(archive: str) -> None:
    """Compile warpspec and its Linux test binaries once and pack them with a manifest."""
    expected = {UNIT_TESTS, *(s for s in cli_suites() if s not in GPU_ONLY_SUITES)}
    output = cargo(
        "test", "--locked", *profile_args(), *warpspec_targets(sorted(expected)),
        "--no-run", "--message-format=json-render-diagnostics", capture=True,
    )
    suites: dict[str, Path] = {}
    cli_bin: Path | None = None
    for line in output.splitlines():
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact" or not msg.get("executable"):
            continue
        target = msg["target"]
        exe = Path(msg["executable"])
        if "test" in target["kind"]:
            suites[target["name"]] = exe
        elif target["name"] == "warpspec" and "bin" in target["kind"]:
            if msg["profile"]["test"]:
                suites[UNIT_TESTS] = exe
            else:
                cli_bin = exe
    if cli_bin is None or suites.keys() != expected:
        fail(f"build-linux-bins built cli={cli_bin} and not {sorted(suites.keys() ^ expected)}")
    root_resolved = ROOT.resolve()

    def stage(src: Path, dest: Path) -> str:
        resolved = src.resolve()
        try:
            rel = resolved.relative_to(root_resolved)
        except ValueError:
            rel = Path("target/prebuilt") / src.name
        dst = dest / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        # a second copy of 5 GB may not fit beside the build on a hosted runner
        try:
            dst.hardlink_to(resolved)
        except OSError:
            shutil.copy2(resolved, dst)
        return str(rel)

    with tempfile.TemporaryDirectory(dir=Path(archive).resolve().parent) as tmp:
        dest = Path(tmp)
        manifest = {
            "commit_sha": head_commit(),
            "warpspec": stage(cli_bin, dest),
            "suites": {name: stage(exe, dest) for name, exe in sorted(suites.items())},
        }
        (dest / "prebuilt-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        subprocess.run(["tar", "-I", f"zstd -q -T0 -3 {ARCHIVE_WINDOW}", "-cf", archive,
                        "-C", tmp, "prebuilt-manifest.json", "target"], check=True)


def prebuilt(suite: str) -> Path | None:
    """The binary of `suite` that build-linux made of this commit, where there is a manifest"""
    manifest_env = os.environ.get("WARPSPEC_PREBUILT_MANIFEST")
    if not manifest_env:
        return None
    manifest = json.loads(Path(manifest_env).read_text())
    built, head = manifest.get("commit_sha"), head_commit()
    if built != head:
        fail(f"prebuilt manifest {manifest_env} is of commit {built}, not {head}")
    rel = manifest.get("suites", {}).get(suite)
    if rel is None:
        fail(f"prebuilt manifest {manifest_env} lacks suite {suite}")
    cli_rel = manifest.get("warpspec")
    if not cli_rel or not (ROOT / cli_rel).is_file():
        fail(f"prebuilt warpspec binary missing at {cli_rel!r}")
    binary = (ROOT / rel).resolve()
    if not binary.is_file():
        fail(f"prebuilt {suite} binary missing at {binary}")
    # cargo makes the directory CARGO_TARGET_TMPDIR names when it builds an integration test
    (ROOT / "target/tmp").mkdir(parents=True, exist_ok=True)
    return binary


def listed(suite: str) -> TestBinary:
    """Compile once and use Cargo's exact artifact for both preflight and execution."""
    binary = prebuilt(suite)
    if binary is None:
        output = cargo("test", "--locked", *profile_args(), "-p", "warpspec", "--test", suite,
                       "--no-run", "--message-format=json-render-diagnostics", capture=True)
        artifacts = [Path(msg["executable"]) for msg in map(json.loads, output.splitlines())
                     if msg["reason"] == "compiler-artifact" and msg.get("executable")
                     and msg["target"]["name"] == suite and "test" in msg["target"]["kind"]]
        if len(artifacts) != 1:
            fail(f"expected one {suite} test binary, found {artifacts}")
        binary = artifacts[0]

    def inventory(*flags: str) -> list[str]:
        out = subprocess.check_output([binary, "--list", "--format", "terse", *flags],
                                      cwd=ROOT, text=True)
        return sorted(line.removesuffix(": test") for line in out.splitlines()
                      if line.endswith(": test"))

    names = inventory()
    if not names:
        fail(f"{suite} lists no tests")
    if suite in NO_IGNORED and (ignored := inventory("--ignored")):
        fail(f"ignored {suite} tests: {', '.join(ignored)}")
    return TestBinary(suite, binary, names)


def load_timings(suite: str, path: str | Path | None = None) -> dict[str, float]:
    """Recorded per-test durations in seconds for `suite`, or `{}` when none exist"""
    source = TIMINGS_PATH if path is None else Path(path)
    if not source.is_file():
        return {}
    raw = json.loads(source.read_text())
    if not isinstance(raw, dict):
        fail(f"{source} must contain a JSON object keyed by suite name")
    # the Rust release inventory hashes the partition under "soundness_audit", so the audit's CI
    # durations have keys of their own. scripts/ci_timings.py records them from a hosted run
    if suite == "soundness_audit":
        measured = "rustc-soundness_audit" if os.environ.get(TEST_RUSTC) == "1" else "ci_soundness_audit"
        suite = measured if measured in raw else suite
    suite_map = raw.get(suite)
    if suite_map is None:
        return {}
    if not isinstance(suite_map, dict):
        fail(f"{source}[{suite!r}] must be an object mapping test names to seconds")
    timings = {}
    for name, seconds in suite_map.items():
        if (
            not isinstance(name, str)
            or isinstance(seconds, bool)
            or not isinstance(seconds, (int, float))
            or not math.isfinite(seconds)
            or seconds <= 0 or seconds > 86400
        ):
            fail(f"{source}[{suite!r}][{name!r}] must be a positive duration of at most 86400 seconds, not {seconds!r}")
        timings[name] = float(seconds)
    return timings


def shards(names: list[str], n: int, timings: dict[str, float] | None = None, *,
           threads: int = 1) -> list[list[str]]:
    """`names` split into `n` shards: LPT-balanced by `timings` when recorded, else round-robin"""
    if len(set(names)) != len(names):
        fail("duplicate test name")
    if not timings or not any(name in timings for name in names):
        return [names[k::n] for k in range(n)]
    # doubled integer microseconds keep equal loads and even-length medians exact in Python and Rust
    micros = {name: max(1, math.floor(seconds * 1_000_000 + 0.5))
              for name, seconds in timings.items()}
    values = sorted(micros.values())
    mid = len(values) // 2
    default_weight = values[mid] + values[(len(values) - 1) // 2]
    weights = {name: 2 * w for name, w in micros.items()}
    ordered = sorted(names, key=lambda name: (-weights.get(name, default_weight), name))
    # libtest starts cases alphabetically, so a very long test can start late.
    # Reserve a worker job when that test alone outlasts the other jobs at
    # full parallelism. Otherwise use ordinary longest-first packing.
    if threads > 1 and n > 1 and len(names) >= n:
        longest, *rest = ordered
        other_work = sum(weights.get(name, default_weight) for name in rest)
        if weights.get(longest, default_weight) * threads * (n - 1) >= other_work:
            return [[longest], *shards(rest, n - 1, timings, threads=threads)]
    buckets: list[list[str]] = [[] for _ in range(n)]
    loads = [0] * n
    for name in ordered:
        idx = min(range(n), key=lambda i: (loads[i], len(buckets[i]), i))
        buckets[idx].append(name)
        loads[idx] += weights.get(name, default_weight)
    return [sorted(bucket) for bucket in buckets]


def suite_shards(suite, names, n, timings):
    return shards(names, n, timings, threads=SHARD_THREADS.get(suite, 1))


def part_timings(part: str) -> dict[str, float]:
    return load_timings("tlc" if part == "macos-tlc" else part)


def parse_shard(part: str, shard: str | None, expected: int) -> int:
    if shard is None:
        fail(f"{part} runs as shards: run {part} K/{expected}")
    try:
        k, n = (int(x) for x in shard.split("/"))
    except ValueError:
        fail(f"a shard is K/N, not {shard!r}")
    if n != expected:
        fail(f"{part} runs in {expected} shards, not {n}")
    if not 1 <= k <= n:
        fail(f"no shard {k} of {n}")
    return k


def check_shard_args(extra: list[str]) -> None:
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


def compared(names: list[str]) -> list[str]:
    """The tests among `names` that check something with TEST_RUSTC as it is"""
    on = os.environ.get(TEST_RUSTC) == "1"
    return [name for name in names if on or ONLY_RUSTC not in name]


def left_out(suites: Iterable[str]) -> list[str]:
    """The libtest arguments that leave out the tests of `suites` that would check nothing"""
    def holds_one(suite: str) -> bool:
        sources = [ROOT / f"tests/{suite}.rs", *(ROOT / "tests" / suite).rglob("*.rs")]
        return any(re.search(rf"\w{ONLY_RUSTC}\b", path.read_text()) for path in sources if path.is_file())

    return [] if os.environ.get(TEST_RUSTC) == "1" or not any(map(holds_one, suites)) else ["--skip", ONLY_RUSTC]


def shard_names(part: str, names: list[str]) -> list[str]:
    """The tests of its suite that `part` shares among its shards"""
    if part == "macos-tlc":
        return [name for name in names if "metal" not in name and "real_rustc" not in name]
    if part == "rustc-cross_product":
        return [name for name in names if not name.endswith(OTHER_CELLS)]
    return names if part in RUSTC_SHARDS else compared(names)


def run_shard(part: str, shard: str | None, extra: list[str], full: bool) -> None:
    suite, n = SHARDED_PARTS[part]
    k = parse_shard(part, shard, n)
    check_shard_args(extra)
    threads = SHARD_THREADS.get(suite)
    if threads is not None and not any(a.split("=", 1)[0] == "--test-threads" for a in extra):
        extra = [*extra, f"--test-threads={threads}"]
    binary = listed(suite)
    names = shard_names(part, binary.names)
    timings = part_timings(part)
    mine = suite_shards(suite, names, n, timings)[k - 1]
    print(f"{suite} shard {k}/{n}: {len(mine)} of {len(names)} tests", file=sys.stderr, flush=True)
    if not mine:
        fail(f"empty shard {shard}")
    if suite == "soundness_audit":
        preview_audit(mine, full)
    run_exact(binary, mine, extra)


TEST_FAILED = re.compile(r"^test (\S+) \.\.\. FAILED$")


def libtest_results(command, env=None):
    proc = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, text=True,
                            bufsize=1, env=env)
    summaries = []
    in_ci = os.environ.get("GITHUB_ACTIONS") == "true"
    assert proc.stdout is not None
    for line in proc.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        if in_ci and (failed := TEST_FAILED.match(line.strip())):
            print(f"::error::test failed: {failed.group(1)}", flush=True)
        if m := SUMMARY.match(line):
            summaries.append(tuple(int(x) for x in m.groups()))
    return proc.wait(), summaries


def run_exact(binary: TestBinary, names: list[str], extra: list[str]) -> None:
    """Require libtest to run the selected tests and filter out the rest."""
    suite, total = binary.suite, len(binary.names)
    command = [str(binary.executable), "--exact", *names, *extra]
    print(f"+ {binary.executable} --exact <{len(names)} tests> "
          + " ".join(extra), file=sys.stderr, flush=True)
    status, summaries = libtest_results(command)
    if len(summaries) != 1:
        fail(f"{suite} printed {len(summaries)} test summaries, not 1 (exit {status})")
    passed, failed, ignored, filtered = summaries[0]
    ran = passed + failed + ignored
    if (ran, filtered) != (len(names), total - len(names)):
        fail(f"{suite} was given {len(names)} of {total} tests, but libtest ran {ran} and "
             f"filtered out {filtered}")
    if suite in NO_IGNORED and ignored:
        fail(f"{ignored} ignored {suite} tests")
    if status != 0:
        sys.exit(status)


def run_all(binary: str, extra: list[str]) -> None:
    """Run every test in a prebuilt libtest binary and fail on zero, ignored or filtered tests."""
    path = Path(binary)
    if not path.is_file() or not os.access(path, os.X_OK):
        fail(f"{binary} is missing or not executable")
    listed = subprocess.run([str(path), "--list"], cwd=ROOT, text=True, capture_output=True)
    if listed.returncode != 0:
        if listed.stdout:
            sys.stdout.write(listed.stdout)
        if listed.stderr:
            sys.stderr.write(listed.stderr)
        fail(f"{path.name}: --list failed with exit {listed.returncode}")
    names = [line.removesuffix(": test") for line in listed.stdout.splitlines() if line.endswith(": test")]
    if not names:
        fail(f"{path.name}: no tests listed")
    command = [str(path), *extra]
    print("+ " + " ".join(command), file=sys.stderr, flush=True)
    status, summaries = libtest_results(command)
    if len(summaries) != 1:
        fail(f"{path.name} printed {len(summaries)} test summaries, not 1 (exit {status})")
    passed, failed, ignored, filtered = summaries[0]
    if ignored:
        fail(f"{path.name}: {ignored} ignored tests")
    if filtered:
        fail(f"{path.name}: {filtered} filtered out tests")
    ran = passed + failed
    if ran != len(names):
        fail(f"{path.name}: expected {len(names)} tests to run, got {ran}")
    if status != 0:
        sys.exit(status)


def cli_names(suites=None):
    """The integration suites no other group runs."""
    elsewhere = set(ALL_SHARDED) | SEPARATE_CLI | GPU_ONLY_SUITES
    return [s for s in suites or cli_suites() if s not in elsewhere]


def cli_shards(suites=None):
    return shards(cli_names(suites), CLI_SHARDS, load_timings("cli"))


def run_cli(part: str, shard: str | None, extra: list[str]) -> None:
    check_shard_args(extra)
    if part == "cli":
        k = parse_shard(part, shard, CLI_SHARDS)
        suites = cli_shards()[k - 1]
    else:
        k = parse_shard(part, shard, RUSTC_SHARDS[part])
        suites = rustc_cli_shards(workspace_at(ROOT))[k - 1]
    print(f"{part} shard {shard}: {', '.join(suites)}", file=sys.stderr, flush=True)
    with every_command() as attempt:
        run_suites(attempt, [*([UNIT_TESTS] if part == "cli" and k == 1 else []), *suites], extra)


def warpspec_targets(suites: list[str]) -> list[str]:
    return ["-p", CLI, *(["--bins"] if UNIT_TESTS in suites else []),
            *(arg for suite in suites if suite != UNIT_TESTS for arg in ("--test", suite))]


def run_suites(attempt: Callable[..., bool], suites: list[str], extra: list[str],
               **options: dict[str, str]) -> None:
    """Whole suites of warpspec, from the prebuilt binaries where there are any"""
    def arguments(group: list[str]) -> list[str]:
        named = any(a.split("=", 1)[0] == "--test-threads" for a in extra)
        return [*extra, *(["--test-threads=1"] if SERIAL_CLI & {*group} and not named else []),
                *left_out(group)]

    built = [binary for suite in suites if (binary := prebuilt(suite))]
    if built:
        for suite, binary in zip(suites, built, strict=True):
            attempt(binary, *arguments([suite]), run=run_binary, **options)
        return
    together = [suite for suite in suites if suite not in SERIAL_CLI]
    for group in filter(None, [together, *([s] for s in suites if s in SERIAL_CLI)]):
        args = arguments(group)
        attempt("test", "--locked", "--no-fail-fast", *profile_args(), *warpspec_targets(group),
                *(["--", *args] if args else []), **options)


def run_binary(binary: Path, *args: str, env: dict[str, str] | None = None) -> None:
    """Runs all tests of a binary as cargo would, from the package's root"""
    command = [str(binary), *args]
    print("+ " + " ".join(command), file=sys.stderr, flush=True)
    status, _ = libtest_results(command, env)
    if status:
        raise subprocess.CalledProcessError(status, command)


@dataclass(frozen=True)
class PlatformCommand:
    """A `cargo test` of a macOS or Windows job, or a shard of tlc.rs"""
    packages: tuple[str, ...]
    # none of them for all targets
    targets: tuple[str, ...] = ()
    arguments: tuple[str, ...] = ()
    tlc: str = ""

    @property
    def selection(self) -> list[str]:
        return [*(arg for name in self.packages for arg in ("-p", name)), *self.targets]


def suite_flags(suites: Iterable[str]) -> tuple[str, ...]:
    return tuple(warpspec_targets(sorted(suites))[2:])


def platform_units(system: str) -> list[str]:
    """What the `cli` jobs of a system share: suites, unit tests and shards of tlc.rs"""
    tlc = SHARDED_PARTS[f"{system}-tlc"][1]
    return sorted([*PLATFORM_CLI, UNIT_TESTS, *([METAL] if system == "macos" else []),
                   *(f"tlc {k}/{tlc}" for k in range(1, tlc + 1))])


def platform_shards(system: str) -> list[list[str]]:
    return shards(platform_units(system), PLATFORM_SHARDS[system], load_timings(f"{system}-cli"))


def platform_commands(system: str, part: str, shard: str | None) -> Iterator[PlatformCommand]:
    """What one macOS or Windows job runs"""
    # the real_rustc tests compile a runner with cargo from a cold cache, which takes minutes on
    # these runners, and Linux runs them. No hosted Mac has a GPU that the Metal tests accept
    skips = ("--skip", "real_rustc", *(("--skip", "metal") if system == "macos" else ()))
    if part == "rustc":
        yield PlatformCommand((CLI,), suite_flags(PLATFORM_RUSTC[system]), skips)
        return
    if part == "generator":
        yield PlatformCommand(("warpspec-gen", "warpspec-cachefile"))
        return
    if part == "core":
        if system == "macos":
            yield PlatformCommand(("warpspec-gen",), ("--lib",))
        yield PlatformCommand(("warpspec-cachefile",))
        units = [UNIT_TESTS, *PLATFORM_CORE, *([METAL] if system == "macos" else PLATFORM_SLOW)]
    else:
        k = parse_shard(f"{system}-{part}", shard, PLATFORM_SHARDS[system])
        units = platform_shards(system)[k - 1]
    suites = {unit for unit in units if unit != METAL and not unit.startswith("tlc ")}
    serial = suites & SERIAL_CLI if system == "macos" else set()
    if suites - serial:
        yield PlatformCommand((CLI,), suite_flags(suites - serial), skips)
    for suite in sorted(serial):
        yield PlatformCommand((CLI,), suite_flags([suite]), (*skips, "--test-threads=1"))
    for unit in units:
        if unit.startswith("tlc "):
            yield PlatformCommand((CLI,), suite_flags(["tlc"]), tlc=unit.removeprefix("tlc "))
    if METAL in units:
        # beside warpspec, so that both use one build of the crates they share
        yield PlatformCommand((CLI, METAL), ("--lib",), ("--skip", "metal"))


def run_platform(system: str, part: str, shard: str | None) -> None:
    commands = list(platform_commands(system, part, shard))
    builds: dict[tuple[str, ...], set[str]] = {}
    for command in commands:
        names = [UNIT_TESTS] if "--bins" in command.targets else []
        names += [value for flag, value in itertools.pairwise(command.targets) if flag == "--test"]
        builds.setdefault(command.packages, set()).update(names)
    test = ("test", "--locked", "--no-fail-fast", *profile_args())
    with every_command() as attempt:
        # one build for all the suites of warpspec, so that cargo links them side by side
        built = []
        for packages, names in builds.items():
            command = next(c for c in commands if c.packages == packages)
            selected = replace(command, targets=suite_flags(names) or command.targets).selection
            built.append(attempt(*test, *selected, "--no-run"))
        if all(built):
            keep_cache()
        for command in commands:
            if command.tlc:
                attempt(f"{system}-tlc", command.tlc, [], False, run=run_shard)
            else:
                arguments = [*command.arguments, *left_out(
                    value for flag, value in itertools.pairwise(command.targets) if flag == "--test")]
                attempt(*test, *command.selection, *(["--", *arguments] if arguments else []))


def library_command(part: str) -> list[str]:
    """The cargo arguments of a job that tests library crates, for all their targets"""
    if part == "crates":
        elsewhere = ["warpspec", *(crate for group in CRATE_JOBS.values() for crate in group)]
        select = ["--workspace", *(arg for crate in elsewhere for arg in ("--exclude", crate))]
    else:
        select = [arg for crate in CRATE_JOBS[part] for arg in ("-p", crate)]
        if part == "crates-lir":
            select += ["--features", "warpspec-lir/runner"]
    return ["test", "--locked", "--no-fail-fast", *profile_args(), *select]


XTASK_COMMAND = ("test", "--locked", "--no-fail-fast", "--manifest-path", "xtask/Cargo.toml")


def separate_cache(suite: str) -> dict[str, str]:
    """The test cache of a suite in CLI_JOBS, which no other suite may share"""
    root = Path(os.environ.get("WARPSPEC_TEST_CACHE_DIR") or ROOT / "target/cli-test-cache")
    return {"WARPSPEC_TEST_CACHE_DIR": str(root.resolve() / suite)}


@dataclass(frozen=True)
class JobCommand:
    """How a Linux job of ci.yml tests one target, and the shared key of the cache it builds from"""
    cache: str
    cargo: tuple[str, ...]
    env: dict[str, str]
    libtest: tuple[str, ...] = ()

    def exactly(self, names: Iterable[str]) -> tuple[str, ...]:
        """The command for these tests alone"""
        env = ("env", *(f"{name}={value}" for name, value in sorted(self.env.items()))) if self.env else ()
        return (*env, "cargo", *self.cargo, "--", "--exact", *names, *self.libtest)


def unit_flag(target: Target) -> str:
    """Cargo's flag for a package's unit tests: those of warpspec are in its command"""
    return "--bins" if target.package == CLI else "--lib"


def host_command(target: Target, workflow: str) -> JobCommand:
    """The command of the host job that runs `target`, cut down to it, with its step's settings"""
    wanted = ("--test", target.suite) if target.suite else ("--lib",)
    for step in re.split(r"^      - ", workflow_jobs(workflow)["host"], flags=re.M):
        for line in re.findall(r"^ +cargo (test .+)$", step, re.M):
            words = shlex.split(re.split(r" (?:\d?>|\|)", line)[0])
            targets = [words[i:i + 2] if word == "--test" else [word]
                       for i, word in enumerate(words) if word in {"--test", "--lib"}]
            if "--no-run" in words or list(wanted) not in targets:
                continue
            kept = [word for i, word in enumerate(words)
                    if word not in {"--test", "--lib"} and words[i - 1] != "--test"]
            settings = re.search(r"^        env:\n((?:          \w+: .+\n)+)", step, re.M)
            env = dict(re.findall(r"^ +(\w+): (.+)$", settings[1], re.M)) if settings else {}
            env = {name: value.replace("${{ github.workspace }}", str(ROOT)) for name, value in env.items()}
            part = re.search(r"matrix\.part == '(\w+)'", step)
            if part is None or any("${{" in value for value in env.values()):
                fail(f"cannot read the host job's step for {line}")
            return JobCommand(f"host-{part[1]}", (*kept, *wanted), env)
    fail(f"no step of the host job runs {' '.join(wanted)}")


def job_command(target: Target) -> JobCommand:
    """How the job that holds `target` tests it on Linux, which decides the features of every crate"""
    if target.package == HOST:
        return host_command(target, (ROOT / ".github/workflows/ci.yml").read_text())
    which = ("--test", target.suite) if target.suite else (unit_flag(target),)
    if target.package == XTASK:
        return JobCommand("test-xtask-ci-test", (*XTASK_COMMAND, *which), {})
    if target.package != CLI:
        part = next((part for part, crates in CRATE_JOBS.items() if target.package in crates), "crates")
        return JobCommand("test-crates-ci-test", (*library_command(part), *which), {})
    threads = 1 if target.suite in SERIAL_CLI else SHARD_THREADS.get(target.suite)
    return JobCommand(
        "build-linux-ci-test", ("test", "--locked", "--no-fail-fast", *profile_args(), "-p", CLI, *which),
        separate_cache(target.suite) if target.suite in SEPARATE_CLI else {},
        (f"--test-threads={threads}",) if threads else ())


def run(part: str, shard: str | None, extra: list[str], full: bool) -> None:
    validate_groups()
    if part in RUSTC_SHARDS or part in {f"{system}-rustc" for system in PLATFORM_RUSTC}:
        os.environ[TEST_RUSTC] = "1"
    if part in {"cli", "rustc-cli"}:
        run_cli(part, shard, extra)
        return
    if part in SHARDED_PARTS:
        run_shard(part, shard, extra, full)
        return
    if part in PLATFORM_PARTS:
        if extra:
            fail(f"{part} takes no libtest arguments")
        run_platform(*part.split("-"), shard)
        return
    if shard is not None:
        fail(f"{part} is not sharded")
    tail = ["--", *extra] if extra else []
    if part == "crates":
        with every_command() as attempt:
            build_then_test(attempt, [*library_command(part), *tail])
    elif part in CRATE_JOBS:
        cargo(*library_command(part), *tail)
    elif part in CLI_JOBS:
        cli_suites()
        with every_command() as attempt:
            for suite in CLI_JOBS[part]:
                run_suites(attempt, [suite], extra, env={**os.environ, **separate_cache(suite)})
    elif part == "xtask":
        suites = [s for s in test_targets("xtask", "xtask/Cargo.toml") if s not in XTASK_NEEDS_TLC]
        tests = [arg for s in suites for arg in ("--test", s)]
        with every_command() as attempt:
            build_then_test(attempt, [*XTASK_COMMAND, "--lib", "--bins", *tests, *tail])
            attempt("run", "--locked", "--manifest-path", "xtask/Cargo.toml", "--", "gen", "models",
                    "--check")
    else:
        fail(f"no part {part}")


def plan(part):
    """Prints the shards of a part and checks that every test is in exactly one"""
    validate_groups()
    if part == "cli":
        suite, n, names = part, CLI_SHARDS, cli_names()
    elif part in PLATFORM_PARTS and part.endswith("-cli"):
        system = part.removesuffix("-cli")
        suite, n, names = part, PLATFORM_SHARDS[system], platform_units(system)
    elif part in SHARDED_PARTS:
        suite, n = SHARDED_PARTS[part]
        names = shard_names(part, listed(suite).names)
    else:
        fail(f"{part} is not sharded")
    unit = "suites" if part.endswith("cli") else "tests"
    timings = part_timings(part)
    use_timings = bool(timings) and any(name in timings for name in names)
    default_weight = statistics.median(timings.values()) if use_timings else 0.0
    split = suite_shards(suite, names, n, timings)
    seen = [name for shard in split for name in shard]
    if sorted(seen) != names or len(set(seen)) != len(seen):
        fail(f"{suite}'s shards do not cover its {len(names)} tests exactly once")
    for k, shard in enumerate(split, 1):
        if use_timings:
            est = sum(timings.get(name, default_weight) for name in shard)
            print(f"{suite} {k}/{len(split)}: {len(shard)} {unit} (~{est:.1f}s)")
        else:
            print(f"{suite} {k}/{len(split)}: {len(shard)} {unit}")
        for name in shard:
            print(f"  {name}")
    print(f"{suite}: {len(names)} {unit} in {len(split)} shards, each in exactly one")


FAST_AUDIT = {
    "let_effects::an_invariants_let_prints_once_per_evaluation",
    "tier0_values::a_cold_check_never_passes_a_spec_whose_evaluation_error_tier0_found",
    "tier0_values::tlc_eval_lists_an_interval_and_a_state_keeps_one_as_written",
}


def run_fixed(suite: str, selected: set[str], extra: list[str], full: bool = False) -> None:
    binary = listed(suite)
    names = binary.names
    missing = selected.difference(names)
    if missing:
        fail(f"no {suite} tests named {sorted(missing)}")
    if suite == "soundness_audit":
        preview_audit(sorted(selected), full)
        # select-audit requires a rule for each source module; libtest sees cfg and macros too
        modules = {p.stem for p in (ROOT / "tests" / suite).glob("*.rs")} - {"support"}
        if sys.platform != "linux":
            # allocation.rs uses Linux address-space limits and compiles only on Linux
            modules.discard("allocation")
        missing = modules - {name.partition("::")[0] for name in names}
        if missing:
            fail(f"no compiled audit tests for {sorted(missing)}")
    run_exact(binary, sorted(selected), extra)


def audit_test_count(module):
    # estimate capacity only. libtest remains the authority for test selection
    path = ROOT / "tests" / "soundness_audit" / f"{module}.rs"
    if not path.is_file():
        return 1
    return max(1, sum(line.strip() == "#[test]" for line in path.read_text().splitlines()))


def audit_matrix(modules):
    """Size the affected matrix without compiling the audit binary."""
    requested = sorted(set(Path(modules).read_text().splitlines()))
    timings = load_timings("soundness_audit")
    costs = {module: [] for module in requested}
    for name, seconds in timings.items():
        module = name.partition("::")[0]
        if module in costs:
            costs[module].append(seconds)
    # without measurements, budget two batches of two tests per worker
    limit = RELEASE_ONLY_SHARDED["soundness_audit"]
    target = sum(timings.values()) / limit if timings else 2 * SHARD_THREADS["soundness_audit"]
    fallback = statistics.median(timings.values()) if timings else 1
    tests = 0
    duration = 0
    for module, recorded in costs.items():
        size = max(audit_test_count(module), len(recorded))
        tests += size
        duration += sum(recorded) + max(0, size - len(recorded)) * fallback
    # Even a small selection may contain one case longer than a worker's
    # wall-time budget. Leave another worker for the rest of the module.
    longest = max((max(times) for times in costs.values() if times), default=0)
    duration = max(duration, longest * SHARD_THREADS["soundness_audit"])
    n = max(1, min(limit, tests, math.ceil(duration / target)))
    print("audit_shards=" + json.dumps([f"{k}/{n}" for k in range(1, n + 1)]))
    print("audit_modules=" + json.dumps(requested))


MAX_PR_TESTS = 200
MAX_PR_TEST_SECONDS = 600
AUDIT_COMMANDS = {"pre-push", "audit", "audit-modules", "affected-audit", "fast-audit"}


def unit_tests(workspace: Workspace, changed: set[str]) -> Iterator[tuple[str, ...]]:
    """The cargo commands that run the unit tests of the packages with a changed file"""
    touched = [package for package in workspace.packages.values()
               if package.root.startswith("crates/") and any(path.startswith(package.root) for path in changed)]
    if any(package.name == "warpspec-host" for package in touched):
        yield ("test", "--locked", "--manifest-path", "crates/host/Cargo.toml", "--features", "dynamic,lean", "--lib")
    if members := sorted(package.name for package in touched if package.name != "warpspec-host"):
        yield ("test", "--locked", *(arg for name in members for arg in ("-p", name)), "--lib")
    if any(path.startswith("src/") for path in changed):
        yield ("test", "--locked", "-p", CLI, "--bins")
    if any(path.startswith("xtask/") for path in changed):
        yield ("test", "--locked", "--manifest-path", "xtask/Cargo.toml", "--lib")


def touched_crates(base: str) -> None:
    for command in unit_tests(workspace_at(ROOT), snapshot(base)[0]):
        cargo(*command)


def preview_audit(selected: list[str], full: bool) -> None:
    timings = load_timings("soundness_audit")
    fallback = statistics.median(timings.values()) if timings else 5.0
    seconds = sum(timings.get(name, fallback) for name in selected)
    estimated = sum(name not in timings for name in selected)
    modules = sorted({name.partition("::")[0] for name in selected})
    print(f"soundness_audit [{', '.join(modules) or 'none'}]: {len(selected)} tests, "
          f"~{seconds:.0f}s serial ({estimated} unmeasured at {fallback:g}s each)",
          file=sys.stderr, flush=True)
    slow = [name for name in selected if timings.get(name, 0) > MAX_PR_TEST_SECONDS]
    if (full or os.environ.get("WARPSPEC_ALLOW_LARGE_PR_AUDIT") == "1"
            or os.environ.get("GITHUB_ACTIONS") == "true"):
        return
    command = f"python3 scripts/ci_tests.py audit-modules {shlex.join(modules)}"
    override = ("To allow the original selection, append --full before any -- separator "
                "or set WARPSPEC_ALLOW_LARGE_PR_AUDIT=1.")
    if slow:
        fail(f"tests over {MAX_PR_TEST_SECONDS}s: {', '.join(slow)}. "
             f"Remove slow modules from:\n  {command}\n{override}")
    if len(selected) > MAX_PR_TESTS:
        parts = math.ceil(len(selected) / MAX_PR_TESTS)
        fail(f"more than {MAX_PR_TESTS} tests. Narrow the modules or split the run "
             f"(repeat for each shard):\n  {command} 1/{parts}\n{override}")


def select_audit(names: list[str], requested: set[str], shard: str | None) -> list[str]:
    selected = sorted(n for n in names if n.partition("::")[0] in requested)
    missing = requested - {n.partition("::")[0] for n in selected}
    if missing:
        fail(f"no audit tests for {sorted(missing)}")
    selected = compared(selected)
    if shard is not None:
        try:
            k, n = (int(x) for x in shard.split("/"))
        except ValueError:
            fail(f"a shard is K/N, not {shard!r}")
        if n < 1 or not 1 <= k <= n:
            fail(f"no shard {k} of {n}")
        mine = suite_shards("soundness_audit", selected, n, load_timings("soundness_audit"))[k - 1]
        print(
            f"soundness_audit affected shard {k}/{n}: {len(mine)} of {len(selected)} selected tests",
            file=sys.stderr,
            flush=True,
        )
        selected = mine
    return selected


def audit(requested: set[str], shard: str | None, full: bool, *,
          pre_push_base: str | None = None) -> int:
    binary = listed("soundness_audit") if requested else None
    selected = select_audit(binary.names if binary else [], requested, shard)
    preview_audit(selected, full)
    if pre_push_base is not None:
        subprocess.run(["just", "fmt-check", "clippy", "gates", pre_push_base], cwd=ROOT, check=True)
        touched_crates(pre_push_base)
    if binary and selected:
        run_exact(binary, selected, [f"--test-threads={SHARD_THREADS['soundness_audit']}"])
    return len(selected)


def local_audit(base: str, full: bool, pre_push: bool) -> None:
    sha = head_commit() if pre_push else None
    modules = cargo("xtask", "select-audit", "--base", base, capture=True)
    count = audit(set(modules.splitlines()), None, full, pre_push_base=base if pre_push else None)
    if pre_push:
        if sha != head_commit():
            fail("HEAD changed during pre-push. Run just pre-push again.")
        print(f"Passed at {sha}: fmt, clippy, architecture, internal IDs, scripts, "
              f"touched crates, audit policy, {count} affected audit tests")


@dataclass(frozen=True)
class Check:
    name: str
    owner: str
    command: tuple[str, ...]

    def failure(self, code: int) -> None:
        repro = shlex.join(self.command)
        print(json.dumps(dict(check=self.name, owner=self.owner, exit=code, repro=repro)),
              file=sys.stderr, flush=True)
        if os.environ.get("GITHUB_ACTIONS") == "true":
            message = f"{self.name} failed ({code}) in {self.owner}. Reproduce with {repro}"
            escaped = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
            print(f"::error::{escaped}", flush=True)
            if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
                with Path(summary).open("a", encoding="utf-8") as output:
                    print(f"### {self.name} failed in {self.owner}\n\n    {repro}\n", file=output)


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT)


def git_paths(*args: str) -> set[str]:
    return {os.fsdecode(p) for p in git(*args).split(b"\0") if p}


def snapshot(base: str) -> tuple[set[str], str]:
    revision = head_commit()
    diff = ("diff", "--name-only", "--no-renames", "-z")
    committed = git_paths(*diff, f"{base}...{revision}", "--")
    dirty = (git_paths(*diff, "--cached", "--") | git_paths(*diff, "--")
             | git_paths("ls-files", "-z", "--others", "--exclude-standard"))
    digest = hashlib.sha256(git("ls-files", "--stage", "-z"))
    digest.update(json.dumps([revision, base, sorted(committed)]).encode())
    for name in sorted(dirty):
        path = ROOT / name
        if path.is_file():
            state = (path.stat().st_mode, hashlib.sha256(path.read_bytes()).hexdigest())
        else:
            state = None
        digest.update(json.dumps([name, state]).encode())
    return committed | dirty, digest.hexdigest()


def target_args(target: Target) -> tuple[str, ...]:
    """What cargo builds for one test target"""
    package = workspace_at(ROOT).packages[target.package]
    if target.suite:
        which = ("--test", target.suite)
    else:
        which = ("--lib",) if package.library else ("--bins",)
    args = ("--locked", "--manifest-path", f"{package.root}Cargo.toml", "-p", package.name, *which)
    if package.name == HOST:
        args += ("--features", "dynamic,lean" if target.suite == "model_abi" else "lean")
    return args


INTERP_UNITS = Target("warpspec-interp", None)


def unit_test_level(target: Target) -> tuple[str, ...]:
    """Cargo's setting that compiles the interpreter's own unit tests unoptimized

    The slice optimizes the interpreter for the suites that search with it. Its unit tests take a
    second at either level, and four times as long to compile at that one.
    """
    if target != INTERP_UNITS or profile_args():
        return ()
    return ("--config", f"profile.dev.package.{target.package}.opt-level=0")


def test_command(target: Target) -> tuple[str, ...]:
    """How the slice builds and runs one test target"""
    return ("cargo", "test", *profile_args(), *unit_test_level(target), *target_args(target))


def slice_units(crates: list[str]) -> None:
    """Compile the crates' own unit tests as the slice does, for the cache it starts from"""
    for crate in crates:
        cargo(*test_command(Target(crate, None))[1:], "--no-run")


def target_owner(target: Target) -> str:
    package = workspace_at(ROOT).packages[target.package]
    if target.suite:
        return f"{package.root}tests/{target.suite}"
    return package.root.rstrip("/") or "src/"


def needs_gpu(target: Target) -> bool:
    """Whether the target runs only through the GPU queue; unit tests need no device, and the
    tests of CUDA that need one are ignored"""
    return target.package == "warpspec-metal" and target.suite is not None or target.suite in GPU_ONLY_SUITES


def edited_target(path: str) -> Target | None:
    """The test target that holds the source `path` itself"""
    workspace = workspace_at(ROOT)
    package = workspace.owner(path)
    if package is None or path.endswith(".md"):
        return None
    if path.startswith(package.root + "tests/"):
        return next(iter(workspace.suites(package, path)), None)
    return Target(package.name, None)


# the checks that run tests
TEST_CHECKS = {"slice", "test", "audit", "fast-audit"}


def smallest_suite(path: str) -> Target | None:
    """The suite that compiles the shared source `path` and takes the least time to run here"""
    seconds = part_timings("cli")
    return min((t for t in workspace_at(ROOT).including(path) if not needs_gpu(t)),
               key=lambda t: (seconds.get(t.suite or "", float("inf")), target_owner(t)), default=None)


def xtask_command(*args: str, binary: Path | None = None) -> tuple[str, ...]:
    if binary is not None:
        return (str(binary), *args)
    if prof := profile_args():
        return ("cargo", "run", "--locked", "--quiet", *prof, "--manifest-path", "xtask/Cargo.toml", "--", *args)
    return ("cargo", "xtask", *args)


def slice_checks(paths: set[str], found: Slice) -> Iterator[Check]:
    """The rules for changed workflows, the tests `paths` reach by name, then the edited targets"""
    if any(p.startswith(".github/workflows/") for p in paths):
        yield Check("workflows", ".github/workflows/", xtask_command("verify", "workflows"))
    if any(p.startswith("scripts/") for p in paths):
        yield Check("scripts", "scripts/", ("python3", "scripts/ci_tests.py", "script-tests"))
    edited = {target for path in paths if (target := edited_target(path))}
    for whole in (*found.handed, *found.unclaimed):
        print(f"slice: all suites, run by ci.yml, because {whole.reason}", file=sys.stderr)
    parts = found.parts
    for whole in found.handed:
        if whole.path.endswith(".rs") and (suite := smallest_suite(whole.path)):
            edited.add(suite)
            parts += (Suite(suite, f"{whole.path}, as its smallest suite"),)
    held = {part.target for part in parts}
    parts += tuple(Suite(target, "edited") for target in sorted(edited - held, key=target_owner))
    parts = join(parts)
    left = []
    for part in sorted(parts, key=lambda p: (p.target != INTERP_UNITS, isinstance(p, Suite),
                                             target_owner(p.target) if p.target.package != ACTION else "")):
        target = part.target
        if target.package == ACTION:
            continue
        owner = target_owner(target)
        if needs_gpu(target):
            print(f"slice: not run, because they need a GPU: the tests of {owner}", file=sys.stderr)
            continue
        idle = left_out([target.suite]) if target.package == CLI and target.suite else []
        if idle and isinstance(part, Tests):
            names = tuple(compared(list(part.names)))
            part = replace(part, names=names) if names else Suite(target, f"{part.reason}, for rustc alone")
            edited.add(target)
        match part:
            case Tests(names=names, reason=reason):
                print(f"slice: {len(names)} tests of {owner}, reached from {reason}", file=sys.stderr)
                yield Check("slice", owner, (*test_command(target), "--", "--exact", *names))
            case Suite(reason=reason) if target not in edited:
                left.append((target.package, reason, target.suite or "unit tests"))
            case Suite() if target == Target(CLI, "soundness_audit"):
                modules = {Path(p).parts[2].removesuffix(".rs") for p in paths
                           if p.startswith("tests/soundness_audit/")}
                shared = modules & {"support", "fixtures"}
                if modules := modules - shared:
                    yield Check("audit", owner, ("python3", "scripts/ci_tests.py", "audit-modules",
                                                 *sorted(modules)))
                if shared or not modules:
                    yield Check("fast-audit", owner, ("python3", "scripts/ci_tests.py", "fast-audit"))
            case Suite(reason=reason):
                print(f"slice: all tests of {owner}, because of {reason}", file=sys.stderr)
                yield Check("test", owner, (*test_command(target), *(["--", *idle] if idle else [])))
    for (package, reason), held in itertools.groupby(sorted(left), key=lambda row: row[:2]):
        names = [name for _, _, name in held]
        print(f"slice: left to CI ({reason}): {package} {', '.join(names)}", file=sys.stderr)


def script_test_classes() -> dict[str, int]:
    """The classes of the script tests, by the tests each holds"""
    import unittest

    def cases(suite: unittest.TestSuite) -> Iterator[unittest.TestCase]:
        for test in suite:
            if isinstance(test, unittest.TestSuite):
                yield from cases(test)
            else:
                yield test

    loader = unittest.TestLoader()
    found = list(cases(loader.discover(str(ROOT / "scripts"))))
    if loader.errors:
        fail(loader.errors[0])
    return dict(Counter(f"{type(t).__module__}.{type(t).__qualname__}" for t in found))


# set for the script tests, which run the commands of the workflows with their handlers replaced
SCRIPT_TESTS = "WARPSPEC_SCRIPT_TESTS"


def script_tests() -> None:
    """Every script test, each class in a process of its own"""
    if os.environ.get(SCRIPT_TESTS):
        fail("a script test started the script tests")
    classes = script_test_classes()
    # the settings of a CI job or of a developer's shell must not decide what a test sees
    env = {k: v for k, v in os.environ.items() if not k.startswith("WARPSPEC_")} | {SCRIPT_TESTS: "1"}

    def attempt(name: str) -> tuple[str, str, bool]:
        ran = subprocess.run([sys.executable, "-m", "unittest", name], cwd=ROOT / "scripts",
                             capture_output=True, text=True, env=env)
        whole = re.search(rf"^Ran {classes[name]} tests? in", ran.stderr, re.M)
        return name, ran.stdout + ran.stderr, ran.returncode == 0 and whole is not None

    # the slowest hold the most tests, so they start first
    order = sorted(classes, key=lambda name: -classes[name])
    with ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as pool:
        failed = []
        for name, output, passed in pool.map(attempt, order):
            if not passed:
                print(output, file=sys.stderr, flush=True)
                failed.append(name)
    if failed:
        fail(f"script tests failed: {', '.join(failed)}")
    print(f"script tests: {sum(classes.values())} passed")


SENTINEL_INPUTS = (".github/workflows/pr-fast-feedback.yml", "specs/sentinel/", "xtask/")


def changes_rust(paths: Iterable[str]) -> bool:
    return any(path.endswith((".rs", "Cargo.toml", "Cargo.lock")) for path in paths)


def require_answer(paths: set[str], found: Slice, checks: list[Check]) -> None:
    """Refuse a pass that no test and no full plan stands behind"""
    if unexplained := [u.reason for u in found.unclaimed if changes_rust({u.path})]:
        fail(f"{unexplained[0]}, so nothing says which tests answer for it")
    if changes_rust(paths) and not any(c.name in TEST_CHECKS for c in checks):
        fail("no test ran for this change to Rust. The jobs of ci.yml decide it")
    if found.handed and pr_plan(paths) != pr_plan(set(), full_batch=True):
        fail(f"{found.handed[0].reason}, but the plan of ci.yml leaves out some of them")


def reaches(workspace: Workspace, paths: set[str], held: Callable[[Claim], bool]) -> bool:
    """Whether a path feeds the sentinel check, can reach all code, or has a claim that is `held`"""
    def one(path: str) -> bool:
        match workspace.claim(path):
            case Claim() as claim:
                return held(claim)
            case Everything() | Unclaimed():
                return not path.startswith(("scripts/", ".github/", "docs/"))
            case Untested():
                return False

    return any(path.startswith(SENTINEL_INPUTS) or one(path) for path in paths)


def reaches_product(workspace: Workspace, paths: set[str]) -> bool:
    """Whether a change can alter what the sentinel models answer, or how they are checked"""
    return reaches(workspace, paths, lambda claim: bool(claim.linked))


def reaches_grader(workspace: Workspace, paths: set[str]) -> bool:
    """Whether a change can alter how xtask grades the sentinel: xtask, what it builds from or reads"""
    return reaches(workspace, paths, lambda claim: XTASK in claim.linked
                   or any(target.package == XTASK for target in claim.whole))


def changed_since(base: str) -> set[str]:
    return git_paths("diff", "--name-only", "--no-renames", "-z", f"{base}...HEAD", "--")


def sliced(base: str, paths: set[str]) -> Slice:
    return slice_of(workspace_at(ROOT), {path: read_edit(ROOT, base, path) for path in sorted(paths)})


def slice_plan(base: str | None) -> None:
    """What the slice job has to install and build, all of it without a base"""
    paths = changed_since(base) if base else set()
    runs = base is None or changes_rust(paths) or any(
        check.name in TEST_CHECKS or check.command[0] == "cargo"
        for check in slice_checks(paths, sliced(base, paths)))
    workspace = workspace_at(ROOT)
    product = base is None or reaches_product(workspace, paths)
    grader = base is None or product and reaches_grader(workspace, paths)
    for name, needed in (("rust", runs or product), ("product", product), ("grader", grader)):
        print(f"{name}={json.dumps(needed)}")


# stands in for the compiler, so that cargo fails where it would compile something
NO_COMPILER = """#!/bin/sh
case "$*" in *-vV*|*--print*) exec "$@" ;; esac
exit 1
"""


def xtask_is_built() -> Path | None:
    """The built xtask binary when cargo finds it current, without compiling or downloading anything"""
    with tempfile.TemporaryDirectory() as folder:
        wrapper = Path(folder) / "no-compiler"
        wrapper.write_text(NO_COMPILER)
        wrapper.chmod(0o755)
        ran = subprocess.run(
            ("cargo", "build", "--locked", "--offline", *profile_args(),
             "--manifest-path", "xtask/Cargo.toml", "--message-format=json"),
            cwd=ROOT, env=dict(os.environ, RUSTC_WRAPPER=str(wrapper)),
            capture_output=True, text=True,
        )
    if ran.returncode != 0:
        return None
    for line in ran.stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact" or not msg.get("executable"):
            continue
        target = msg["target"]
        if target["name"] == "xtask" and "bin" in target["kind"]:
            exe = Path(msg["executable"])
            return exe if exe.is_file() else None
    return None


def format_checks() -> Iterator[Check]:
    yield Check("fmt", "the workspace", ("cargo", "fmt", "--all", "--check"))
    for folder in ("xtask", "xtask/fetch-corpus"):
        yield Check("fmt", folder, ("cargo", "fmt", "--manifest-path", f"{folder}/Cargo.toml", "--check"))


def repository_checks(base: str, xtask: Path | None = None) -> Iterator[Check]:
    """The checks of the quick gate that xtask makes of a pull request, the longest first"""
    titled = ("--check-env", "PR title", "PR_TITLE") if "PR_TITLE" in os.environ else ()
    for name, *command in (
        ("kept-tests", "verify", "kept-tests", "check", "--base", base),
        ("kept-answers", "verify", "kept-answers", "history", "--base", base),
        ("check-internal-ids", "check-internal-ids"),
        ("check-internal-ids", "check-internal-ids", "--commit-range", f"{base}..HEAD", *titled),
        ("release-inventory", "verify", "release-inventory"),
        ("check-arch", "check-arch"),
    ):
        yield Check(name, "the repository", xtask_command(*command, binary=xtask))


# The longest first, so that two at a time end soonest
SOURCE_CHECKS = ("kept-tests", "check-arch", "release-inventory", "check-internal-ids")


def run_beside(check: Check) -> bool:
    """Run a check at the lowest priority and print what it says in one piece"""
    started = time.monotonic()
    nice = ("nice", "-n", "19") if shutil.which("nice") else ()
    ran = subprocess.run((*nice, *check.command), cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, errors="replace")
    took = f"{check.name} ({check.owner}) in {time.monotonic() - started:.2f}s, beside the tests"
    said = ran.stdout if ran.returncode else ""
    print(f"+ {shlex.join(check.command)}\n{said}  {'FAILED' if ran.returncode else 'ok'} {took}",
          file=sys.stderr, flush=True)
    if ran.returncode:
        check.failure(ran.returncode)
    return ran.returncode == 0


def run_all_beside(checks: list[Check]) -> bool:
    """Run checks of the sources alone two at a time, each to its end"""
    with ThreadPoolExecutor(2) as pool:
        return all(list(pool.map(run_beside, checks)))


def run_static(base: str, paths: set[str]) -> bool:
    """The checks that read the sources alone, each to its end. Without a current xtask, those
    that need it are left to the quick gate of ci.yml"""
    checks = []
    if xtask := xtask_is_built():
        checks += repository_checks(base, xtask)
    else:
        print("slice: left to quick-gate in ci.yml, because xtask has to be compiled: "
              "the checks of the repository", file=sys.stderr, flush=True)
    if changes_rust(paths):
        checks += format_checks()
    return run_all_beside(checks)


def run_slice(base: str) -> None:
    """Run the tests a pull request's changed lines reach, and the static checks beside them"""
    started = time.monotonic()
    paths = changed_since(base)
    found = sliced(base, paths)
    checks = list(slice_checks(paths, found))
    with ThreadPoolExecutor(1) as pool:
        static = pool.submit(run_static, base, paths)
        passed = run_checks(checks)
        tested = time.monotonic() - started
        require_answer(paths, found, checks)
        passed = static.result() and passed
    if not passed:
        sys.exit(1)
    print(f"slice: passed {len(checks)} checks in {tested:.2f}s, and the static checks beside them "
          f"after {time.monotonic() - started:.2f}s")


def impact(paths: set[str], *, base: str | None = None, quick: bool = False,
           found: Slice = Slice()) -> Iterator[Check]:
    workflows = sorted(p for p in paths if p.startswith(".github/workflows/")
                       and p.endswith((".yml", ".yaml")) and (ROOT / p).is_file())
    if workflows:
        yield Check("actionlint", ".github/workflows/", ("actionlint", *workflows))
    yield from slice_checks(paths, found)
    claim = combined_claim(workspace_at(ROOT), paths)
    if claim or changes_rust(paths):
        yield from ratchet_checks(claim)
    yield Check("check-arch", "xtask/", xtask_command("check-arch"))
    yield Check("check-internal-ids", "xtask/", xtask_command("check-internal-ids",
                                                               "--include-untracked"))
    if base and any(p.endswith((".rs", "Cargo.toml")) or p.startswith(KEPT_TESTS_DATA) for p in paths):
        yield Check("kept-tests", "xtask/", xtask_command("verify", "kept-tests", "check", "--base", base))
    if any(p.startswith(INVENTORY_DATA) for p in paths):
        yield Check("release-inventory", "xtask/", xtask_command("verify", "release-inventory"))
    if not quick:
        for target in sorted({t for p in paths if (t := edited_target(p))}, key=target_owner):
            yield Check("clippy", target_owner(target),
                        ("cargo", "clippy", *target_args(target), "--", "-D", "warnings"))


def run_checks(checks: list[Check]) -> bool:
    passed = True
    for check in checks:
        ran = ""
        started = time.monotonic()
        print("+ " + shlex.join(check.command), file=sys.stderr, flush=True)
        try:
            if check.command[:2] == ("python3", "scripts/ci_tests.py"):
                dispatch(list(check.command[2:]))
            elif check.name in {"slice", "test"}:
                status, summaries = libtest_results(check.command)
                if status:
                    raise subprocess.CalledProcessError(status, check.command)
                count = sum(passed for passed, _, _, _ in summaries)
                ran = f", {count} tests"
                if not count:
                    fail(f"no tests passed for {check.owner}")
                if "--exact" in check.command:
                    names = check.command[check.command.index("--exact") + 1:]
                    if count != len(names):
                        fail(f"{count} of the {len(names)} tests selected in {check.owner} ran")
            else:
                subprocess.run(check.command, cwd=ROOT, check=True)
        except subprocess.CalledProcessError as error:
            check.failure(error.returncode)
        except SystemExit as error:
            check.failure(int(error.code or 1))
        except (OSError, ValueError) as error:
            print(error, file=sys.stderr)
            check.failure(1)
        else:
            print(f"  ok {check.name} ({check.owner}{ran}) in {time.monotonic() - started:.2f}s",
                  file=sys.stderr, flush=True)
            continue
        passed = False
    return passed


def fingerprint(tree: str, paths: set[str], checks: list[Check]) -> str | None:
    digest = hashlib.sha256()
    env = {k: v for k, v in os.environ.items()
           if k.startswith(("CARGO_", "RUST", "WARPSPEC_", "TLA2TOOLS_", "PYTHON"))}
    digest.update(json.dumps([tree, sorted(paths), [c.command for c in checks], sys.version, env],
                             sort_keys=True).encode())
    versions = [("rustc", "-vV"), ("cargo", "--version")]
    if any(c.name == "clippy" for c in checks):
        versions.append(("cargo", "clippy", "--version"))
    if any(c.name == "actionlint" for c in checks):
        versions.append(("actionlint", "-version"))
    for command in versions:
        try:
            digest.update(subprocess.check_output(command, cwd=ROOT))
        except (OSError, subprocess.CalledProcessError):
            return None
    return digest.hexdigest()


def fast_local(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(prog="ci_tests.py fast-local")
    parser.add_argument("--base", default="origin/master")
    parser.add_argument("--paths", nargs="+")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--quick", action="store_true",
                        help="Skip clippy for fast inner-loop incremental feedback")
    options = parser.parse_args(argv)
    started = time.monotonic()
    changed, tree = snapshot(options.base)
    paths = set(options.paths) if options.paths else changed
    preflight = Check("preflight", "scripts/ci_tests.py", ("python3", "scripts/ci_tests.py", "validate"))
    found = sliced(options.base, paths)
    checks = list(impact(paths, base=options.base if not options.paths else None,
                         quick=options.quick, found=found))
    if options.dry_run:
        for check in [preflight, *checks]:
            print(f"{check.owner}  {shlex.join(check.command)}")
        return
    with local_build(local=True):
        stamp = Path(os.environ["CARGO_TARGET_DIR"]) / ("fast-local-quick.sha256" if options.quick else "fast-local.sha256")
        key = fingerprint(tree, paths, checks)
        if key and not options.force and stamp.is_file() and stamp.read_text() == key:
            print(f"fast-local: reused (unchanged) in {time.monotonic() - started:.2f}s")
            return
        stamp.unlink(missing_ok=True)
        valid = run_checks([preflight])
        if not valid:
            checks = [c for c in checks if c.name not in {"slice", "test", "audit", "fast-audit", "ratchets"}]
        static = [c for name in SOURCE_CHECKS for c in checks if c.name == name]
        with ThreadPoolExecutor(1) as pool:
            beside = pool.submit(run_all_beside, static)
            passed = run_checks([c for c in checks if c not in static]) and valid
            if valid:
                require_answer(paths, found, checks)
            passed = beside.result() and passed
        if not passed:
            sys.exit(1)
        if snapshot(options.base)[1] != tree:
            fail("inputs changed during fast-local, rerun the checks")
        if key:
            stamp.write_text(key)
        print(f"fast-local: passed {len(checks) + 1} checks in {time.monotonic() - started:.2f}s")


def main(argv: list[str]) -> None:
    command = argv[0] if argv else ""
    if command == "fast-local":
        fast_local(argv[1:])
        return
    if command == "touched-crates":
        with local_build(local=True):
            dispatch(argv)
        return
    if command in AUDIT_COMMANDS or command in {"run", "plan"}:
        validate_audit(ROOT / "tests")
        with local_build():
            dispatch(argv)
    else:
        dispatch(argv)


def dispatch(argv: list[str]) -> None:
    args, extra = argv, []
    if "--" in argv:
        i = argv.index("--")
        args, extra = argv[:i], argv[i + 1:]
    # a plan's --full asks for every job, not for audits above the local limit
    full = args[-1:] == ["--full"] and args[0] != "pr-plan"
    if full:
        if args[0] not in AUDIT_COMMANDS and args[:2] != ["run", "soundness_audit"]:
            fail("--full applies only to audit runs")
        args = args[:-1]
    match args:
        case ["--help"] | ["-h"] if not extra:
            print(__doc__)
        case ["validate"] if not extra:
            validate()
        case ["audit-matrix", modules] if not extra:
            audit_matrix(modules)
        case ["fast-audit"] if not extra:
            run_fixed("soundness_audit", FAST_AUDIT, [], full)
        case ["touched-crates", base] if not extra:
            touched_crates(base)
        case ["pre-push" | "audit", base] if not extra:
            local_audit(base, full, args[0] == "pre-push")
        case ["audit-modules", *requested] if requested and not extra:
            shard = requested.pop() if len(requested) > 1 and "/" in requested[-1] else None
            audit(set(requested), shard, full)
        case ["affected-audit", modules] if not extra:
            audit(set(Path(modules).read_text().splitlines()), None, full)
        case ["affected-audit", modules, shard] if not extra:
            audit(set(Path(modules).read_text().splitlines()), shard, full)
        case ["matrix"] if not extra:
            matrix()
        case ["matrix", "--include-soundness"] if not extra:
            matrix(include_soundness=True)
        case ["matrix", "--soundness-only", ids] if not extra:
            matrix(soundness_only=True, ids=ids)
        case ["audit-summary", directory, sha, ids] if not extra:
            audit_summary(directory, sha, ids)
        case ["matrix", "--soundness-only"] if not extra:
            matrix(soundness_only=True)
        case ["pr-plan", "--full"] if not extra:
            emit_pr_plan(full_batch=True)
        case ["pr-plan", "--full", "--include-soundness"] if not extra:
            emit_pr_plan(full_batch=True, include_soundness=True)
        case ["pr-plan", "--base", base] if not extra:
            emit_pr_plan(base=base, full_batch=False)
        case ["quick-pr"] if not extra:
            quick_pr()
        case ["quick-pr", "--base", base] if not extra:
            quick_pr(base=base)
        case ["script-tests"] if not extra:
            script_tests()
        case ["slice-plan"] if not extra:
            slice_plan(None)
        case ["slice-plan", "--base", base] if not extra:
            slice_plan(base)
        case ["slice", "--base", base] if not extra:
            run_slice(base)
        case ["slice-units", *crates] if crates and not extra:
            slice_units(crates)
        case ["kani-matrix"] if not extra:
            kani_matrix(ROOT)
        case ["kani-matrix", "--base", base] if not extra:
            kani_matrix(ROOT, base)
        case ["miri-plan"] if not extra:
            miri_plan(ROOT)
        case ["miri-plan", "--base", base] if not extra:
            miri_plan(ROOT, base)
        case ["build-linux-bins", archive] if not extra:
            build_linux_bins(archive)
        case ["run", part]:
            run(part, None, extra, full)
        case ["run", part, shard]:
            run(part, shard, extra, full)
        case ["run-all", binary]:
            run_all(binary, extra)
        case ["plan", suite] if not extra:
            plan(suite)
        case _:
            print(__doc__, file=sys.stderr)
            sys.exit(2)


def ci_check(argv: list[str]) -> Check:
    label = " ".join(argv[:3])
    repro = list(argv)
    owner = "scripts/ci_tests.py"
    match argv:
        case ["run", part, *_]:
            if part in SHARDED_PARTS:
                owner = f"tests/{SHARDED_PARTS[part][0]}.rs"
            elif part in CRATE_JOBS:
                owner = ", ".join(CRATE_JOBS[part])
            elif part in {"crates", "xtask"}:
                owner = part + "/"
            else:
                owner = "tests/" + ", ".join(CLI_JOBS.get(part, ("CLI",)))
            if part == "soundness_audit" and "--full" not in repro:
                repro.insert(repro.index("--") if "--" in repro else len(repro), "--full")
        case ["affected-audit", modules, *shard]:
            owner = "tests/soundness_audit/"
            if Path(modules).is_file():
                repro = ["audit-modules", *Path(modules).read_text().splitlines(), *shard, "--full"]
        case ["fast-audit"]:
            owner = "tests/soundness_audit/"
    return Check(label, owner, ("python3", "scripts/ci_tests.py", *repro))


def entrypoint(argv: list[str]) -> None:
    try:
        main(argv)
    except (Exception, SystemExit) as error:
        code = error.code if isinstance(error, SystemExit) else getattr(error, "returncode", 1)
        if code and os.environ.get("GITHUB_ACTIONS") == "true" and argv[:1] != ["fast-local"]:
            ci_check(argv).failure(code)
        if isinstance(error, subprocess.CalledProcessError):
            sys.exit(code or 1)
        raise


if __name__ == "__main__":
    entrypoint(sys.argv[1:])
