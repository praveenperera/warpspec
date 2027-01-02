#!/usr/bin/env python3
"""What CI leaves out of a pull request on purpose, and what runs it instead

  ci_skips.py           prints the tables of docs/fast-feedback.md
  ci_skips.py --write   puts them there

The planner says which jobs a focused plan can leave out. Each of them belongs to one row of
SKIPS, and the workflows say whether the jobs that stand in for it exist and start as stated. A
check that runs in no workflow belongs to HOLES instead. test_ci_skips.py holds all of this.
"""

from __future__ import annotations

import re
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass
from enum import Enum

from ci_tests import (CLI, METAL_JOB, PLATFORM_RUSTC, RELEASE_ONLY_SHARDED, ROOT, SAMPLED, XTASK, Claim, Target,
                      focused_plan, linux_matrix, pr_plan, unplanned_targets, workspace_at)

DOC = ROOT / "docs/fast-feedback.md"
START, END = "<!-- skips: scripts/ci_skips.py --write -->\n", "<!-- end of skips -->\n"


class Trigger(Enum):
    """What starts a workflow, and the patterns its text must match"""

    FULL_BATCH = ("`full-ci` label or push to `master`",
                  r"^  push:\n    branches: \[master\]$",
                  r"^ +FULL_BATCH: .*event_name != 'pull_request'.*'full-ci'")
    PUSH = "push to `master`", r"^  push:\n    branches: \[master\]$"
    MASTER = "push to `master`", r"^  push:\n    branches:\n      - master\n    tags:"
    MASTER_PATHS = ("push to `master` that changes those paths",
                    r"^  push:\n    branches: \[master\]\n    paths:")
    NIGHTLY = "nightly on `master`", r"^  schedule:\n(?: +#.*\n)* +- cron:"
    TAG = "version tag", r'^    tags:\n      - "v\*"$'
    HAND = "by hand", r"^  workflow_dispatch:"

    @property
    def text(self) -> str:
        return self.value[0]

    def starts(self, workflow: str) -> bool:
        return all(re.search(pattern, workflow, re.M) for pattern in self.value[1:])


@dataclass(frozen=True)
class Job:
    workflow: str
    job: str
    # the matrix entry, empty for a job without a matrix
    name: str = ""


@dataclass(frozen=True)
class Run:
    """A trigger of the skipped job's own workflow, or of the job in another that calls it"""

    trigger: Trigger
    caller: Job | None = None


@dataclass(frozen=True)
class Skip:
    check: str
    holds: Callable[[Job], bool]
    pull_request: str
    reason: str
    runs: tuple[Run, ...]


@dataclass(frozen=True)
class Hole:
    check: str
    targets: frozenset[Target]
    reason: str
    command: str


BATCH = (Run(Trigger.FULL_BATCH),)
AUDIT = (Run(Trigger.NIGHTLY, Job("nightly-soundness.yml", "audit")),
         Run(Trigger.TAG, Job("release.yml", "soundness-audit")), Run(Trigger.HAND))

ARCHIVES = tuple(Job("release.yml", job) for job in ("build-linux", "upload-assets", "crates-smoke"))
PROOFS = (Job("kani.yml", "verify"), Job("miri.yml", "miri-core"), Job("miri.yml", "miri-tableau"),
          Job("lean.yml", "verify"))
KEPT_ANSWERS = Job("kept-answers.yml", "check")
FUZZ_TESTS = Job("fuzztla-nightly.yml", "tlc-tests", "fuzz_diff")
TRACE_VALIDATE = Job("fuzztla-nightly.yml", "tlc-checks", "trace_validate")
FORMAL_MODELS = Job("fuzztla-nightly.yml", "tlc-checks", "formal-models")
FUZZ = (FUZZ_TESTS, *(Job("fuzztla-nightly.yml", job) for job in ("random", "random-cases", "adversarial")))
TLC_CHECKS = (TRACE_VALIDATE, FORMAL_MODELS)
SENTINEL = Job("pr-fast-feedback.yml", "slice", "sentinel")
GRADER = Job("pr-fast-feedback.yml", "slice", "sentinel_grader")


def linux(job: Job) -> bool:
    return job.workflow == "ci.yml" and job.job in {"tests", "tests-prebuilt"}


def later_shard(job: Job) -> bool:
    part, _, shard = job.name.partition(" ")
    return linux(job) and part in SAMPLED and not shard.startswith("1/")


SKIPS = (
    Skip("Linux test jobs",
         lambda job: linux(job) and not later_shard(job),
         "the crate graph or a file the tests name connects the change to the job",
         "the change cannot fail them", BATCH),
    Skip("The other CLI shards", later_shard,
         "the shard holds a changed suite, or a changed file that its suite names",
         "shard 1 stands for the rest when a change only links into the command", BATCH),
    Skip("macOS suites", lambda job: job.job == "macos" and job.name != METAL_JOB["name"],
         "`core` for code that differs by system or a changed core suite, with only the unit "
         "tests of the generator",
         "Linux runs the same tests", BATCH),
    Skip("Build of the Metal tests", lambda job: job.job == "macos" and job.name == METAL_JOB["name"],
         "the change touches the Metal crate or a suite the job builds. A change to a crate that "
         "they share with Linux does not start it",
         "the full batch before the merge builds them, and no job runs them (see the holes below)",
         BATCH),
    Skip("Windows suites", lambda job: job.job == "windows",
         "`core` for code that differs by system or a changed core suite",
         "Linux runs the same tests", BATCH),
    Skip("Standalone host and installed action", lambda job: job.job in {"host", "action"},
         "the change reaches the host crate, or what the action installs and checks",
         "the change cannot fail them", BATCH),
    Skip("`rustc` comparison",
         lambda job: job.job == "platform-rustc" or job.workflow == "soundness-audit.yml" and job.name.startswith("rustc-"),
         "the `soundness-audit` label asks for it",
         "it builds one runner per spec and costs more than all other tests", AUDIT),
    Skip("Full soundness audit", lambda job: job.name.startswith("soundness_audit "),
         "always the fixed regressions and the modules the change selects",
         f"it adds {RELEASE_ONLY_SHARDED['soundness_audit']} long jobs", AUDIT),
    Skip("Release archives and packaged install", ARCHIVES.__contains__,
         "the change touches the release files, npm packages or manifests",
         "they take about 20 minutes, and `master` checks them before any tag",
         (Run(Trigger.MASTER),)),
    Skip("Kani, Miri and Lean", PROOFS.__contains__,
         "the change touches a crate that a Kani or Miri job builds, a cargo manifest or lockfile, the "
         "planner, or the Lean sources",
         "each proves named crates or models", (Run(Trigger.MASTER_PATHS), Run(Trigger.HAND))),
    Skip("Answers of the previous release", KEPT_ANSWERS.__eq__, "never",
         "the build does not give every recorded answer yet, so each pull request would fail. "
         "`preflight` checks that no recorded answer changes",
         (Run(Trigger.NIGHTLY, Job("nightly-soundness.yml", "kept-answers")),
          Run(Trigger.TAG, Job("release.yml", "kept-answers")))),
    Skip("Sentinel models and their TLC samples", SENTINEL.__eq__,
         "the change can reach the product, the models or `xtask`",
         "a test, a script or documentation cannot change an answer of the product",
         (Run(Trigger.PUSH),)),
    Skip("Tests of the sentinel's grader", GRADER.__eq__,
         "the change can reach `xtask`, a crate it builds from, or the models",
         "the grader's tests run on fake checkers, so a change to the product alone cannot fail them",
         (Run(Trigger.PUSH),)),
    Skip("Generated specs against TLC", FUZZ.__contains__, "never",
         "it needs Java and TLC, and new specs each night find more than the same ones per change",
         (Run(Trigger.NIGHTLY, Job("nightly-soundness.yml", "fuzz")), Run(Trigger.HAND))),
    Skip("Trace validation against TLC", TRACE_VALIDATE.__eq__, "never",
         "it needs Java and TLC",
         (Run(Trigger.NIGHTLY, Job("nightly-soundness.yml", "fuzz")), Run(Trigger.HAND))),
    Skip("TLC receipts of the models in `formal/`", FORMAL_MODELS.__eq__, "never",
         "it needs Java and TLC",
         (Run(Trigger.NIGHTLY, Job("nightly-soundness.yml", "fuzz")), Run(Trigger.HAND))),
)

HOLES = (
    Hole("CUDA suite", frozenset({Target(CLI, "cuda_matrix")}), "no free runner has an NVIDIA GPU",
         "cargo test --locked --test cuda_matrix -- --ignored --test-threads=1"),
    Hole("CUDA, NVRTC and `ptxas` tests of the other suites", frozenset(),
         "no free runner has an NVIDIA GPU or its toolkit. "
         "[Releasing](releasing.md#run-the-cuda-tests-on-an-nvidia-machine) has all the commands",
         "cargo test --locked -p warpspec-cuda -- --ignored"),
    Hole("Metal suite", frozenset({Target(CLI, "metal_matrix")}),
         "it needs a GPU the Metal backend accepts",
         "cargo test --locked --test metal_matrix -- --ignored --test-threads=1"),
    Hole("Metal tests of the other suites", frozenset(),
         "the free runner's GPU is not accepted, so `macos (metal-build)` only builds them. "
         "[Releasing](releasing.md#run-the-metal-tests-on-a-mac) has all the commands",
         "cargo test --locked -p warpspec-metal"),
)


def ci_jobs(plan: Mapping) -> set[Job]:
    return {
        *(Job("ci.yml", "tests", j["name"]) for j in plan["direct_matrix"]["include"]),
        *(Job("ci.yml", "tests-prebuilt", j["name"]) for j in plan["prebuilt_matrix"]["include"]),
        *(Job("ci.yml", "macos", j["name"]) for j in plan["macos_matrix"]),
        *(Job("ci.yml", "windows", j["name"]) for j in plan["windows_matrix"]),
        *(Job("ci.yml", job) for job in ("host", "action") if plan[f"run_{job}"]),
    }


def left_out() -> set[Job]:
    """Every job some pull request goes without"""
    least = focused_plan(workspace_at(ROOT), Claim(frozenset(), frozenset()))
    audit = {Job("soundness-audit.yml", "shards", j["name"])
             for j in linux_matrix(soundness_only=True)}
    audit |= {Job("soundness-audit.yml", "platform-rustc", f"{system}-rustc") for system in PLATFORM_RUSTC}
    return (ci_jobs(pr_plan(set(), full_batch=True)) - ci_jobs(least) | audit
            | {*ARCHIVES, *PROOFS, KEPT_ANSWERS, SENTINEL, GRADER, *FUZZ, *TLC_CHECKS})


def read_workflows() -> dict[str, str]:
    return {p.name: p.read_text() for p in (ROOT / ".github/workflows").glob("*.yml")}


def job_text(workflow: str, job: str) -> str | None:
    found = re.search(rf"^  {re.escape(job)}:\n((?:    .*\n|\n| *#.*\n)*)",
                      workflow.partition("\njobs:\n")[2], re.M)
    return found and found[1]


def problems(skips: Iterable[Skip], holes: Iterable[Hole], jobs: set[Job],
             workflows: Mapping[str, str]) -> Iterator[str]:
    """Jobs without a reason, and reasons that name a job or a trigger that is not there"""
    skips = tuple(skips)
    for job in sorted(jobs, key=str):
        rows = [skip.check for skip in skips if skip.holds(job)]
        if len(rows) != 1:
            yield f"{job.workflow} {job.job} {job.name}: {rows or 'skipped without a reason'}"
    for skip in skips:
        held = [job for job in jobs if skip.holds(job)]
        if not held:
            yield f"{skip.check}: no job is left out"
        for job in held:
            if job_text(workflows[job.workflow], job.job) is None:
                yield f"{skip.check}: {job.workflow} has no job {job.job}"
        for run in skip.runs:
            for called in {job.workflow for job in held}:
                home = run.caller.workflow if run.caller else called
                if not run.trigger.starts(workflows[home]):
                    yield f"{skip.check}: {home} does not start on {run.trigger.text}"
                if run.caller and f"uses: ./.github/workflows/{called}\n" not in (
                        job_text(workflows[home], run.caller.job) or ""):
                    yield f"{skip.check}: {home} {run.caller.job} does not call {called}"
    placed = ({Target(CLI, suite) for suite in RELEASE_ONLY_SHARDED}
              | {Target(XTASK, job.name) for job in (FUZZ_TESTS, TRACE_VALIDATE)})
    placed = placed.union(*(hole.targets for hole in holes))
    for target in sorted(unplanned_targets() ^ placed, key=str):
        yield f"{target.package}/{target.suite}: in no job, row or hole, or in two"


def names(jobs: Iterable[Job]) -> str:
    """Matrix entries by part, with the shards of a part as a range"""
    shards = defaultdict(list)
    for job in jobs:
        part, _, shard = (job.name or job.job).partition(" ")
        shards[part].append(shard)
    def text(part: str, found: list[str]) -> str:
        if not any(found):
            return f"`{part}`"
        ks = sorted(int(shard.partition("/")[0]) for shard in found)
        total = found[0].partition("/")[2]
        assert ks == list(range(ks[0], ks[-1] + 1)), (part, ks)
        span = f"{ks[0]}" if len(ks) == 1 else f"{ks[0]}–{ks[-1]}"
        return f"`{part}` {span} of {total}"
    return ", ".join(text(part, found) for part, found in sorted(shards.items()))


def where(skip: Skip, held: Iterable[Job]) -> str:
    homes = defaultdict(list)
    for run in skip.runs:
        places = [run.caller] if run.caller else sorted(
            {Job(job.workflow, job.job) for job in held}, key=str)
        text = ", ".join(f"`{job.workflow}` `{job.job}`" for job in places)
        homes[text].append(run.trigger.text)
    return "; ".join(f"{text}: {' or '.join(triggers)}" for text, triggers in homes.items())


def table(header: tuple[str, ...], rows: Iterable[tuple[str, ...]]) -> str:
    return "".join(f"| {' | '.join(row)} |\n" for row in [header, ("---",) * len(header), *rows])


def capital(text: str) -> str:
    return text[:1].upper() + text[1:]


def tables() -> str:
    jobs = left_out()
    rows = []
    for skip in SKIPS:
        held = [job for job in jobs if skip.holds(job)]
        rows.append((skip.check, names(held), capital(skip.pull_request), capital(skip.reason),
                     where(skip, held)))
    return (table(("Check", "Jobs", "On a focused pull request it runs when", "Why it can wait",
                   "Where it runs instead"), rows)
            + "\nThese checks run in no workflow. They are known holes, not intentional skips:\n\n"
            + table(("Check", "Reason", "Command"),
                    ((h.check, capital(h.reason), f"`{h.command}`") for h in HOLES)))


def documented(text: str) -> str:
    return text.partition(START)[2].partition(END)[0]


def main(argv: list[str]) -> None:
    if argv == ["--write"]:
        text = DOC.read_text()
        before, start, rest = text.partition(START)
        _, end, after = rest.partition(END)
        if not start or not end:
            sys.exit(f"{DOC} has no place for the tables")
        DOC.write_text(before + start + "\n" + tables() + "\n" + end + after)
    elif argv:
        sys.exit(__doc__)
    else:
        print(tables(), end="")


if __name__ == "__main__":
    main(sys.argv[1:])
