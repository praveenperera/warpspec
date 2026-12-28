"""Confirm the verified record against the current GitHub tag and workflow attempts."""

import json
import os
import subprocess
import sys
from pathlib import Path

from ci_tests import RELEASE_ONLY_SHARDED

WORKFLOWS = {
    "CI": ".github/workflows/ci.yml",
    "Soundness audit": ".github/workflows/soundness-audit.yml",
    "FuzzTLA stock matrix": ".github/workflows/fuzztla-matrix.yml",
    "FuzzTLA nightly": ".github/workflows/fuzztla-nightly.yml",
    "Nightly soundness": ".github/workflows/nightly-soundness.yml",
}


def github(path):
    repo = os.environ["GITHUB_REPOSITORY"]
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))


def succeeded(job):
    return job.get("status") == "completed" and job.get("conclusion") == "success"


def verify_shards(run_id, attempt, *, nightly, checkout):
    path = f"actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100"
    page = github(path)
    jobs = page["jobs"]
    # a failed fuzz job on a later page must not escape verification
    total = page.get("total_count", len(jobs))
    for offset in range(100, total, 100):
        jobs.extend(github(f"{path}&page={offset // 100 + 1}")["jobs"])
    if len(jobs) != total:
        raise ValueError(f"run {run_id} attempt {attempt}: incomplete job list")
    count = RELEASE_ONLY_SHARDED["soundness_audit"]
    remaining = {f"test (soundness_audit {i}/{count})" for i in range(1, count + 1)}
    for job in jobs:
        name = job["name"]
        if nightly:
            name = name.removeprefix("audit / ")
        if not name.startswith("test (soundness_audit "):
            continue
        if name not in remaining or not succeeded(job):
            raise ValueError(f"run {run_id} attempt {attempt}: invalid audit job {name}")
        # head_sha identifies the dispatch commit, not the ref the audit checked out
        if checkout is not None:
            checks = [step for step in job.get("steps", [])
                      if step["name"].startswith("Verify audit checkout ")]
            if (len(checks) != 1 or checks[0]["name"] != f"Verify audit checkout {checkout}"
                    or not succeeded(checks[0])):
                raise ValueError(f"run {run_id} attempt {attempt}: unverified checkout for {name}")
        remaining.remove(name)
    if remaining:
        raise ValueError(f"run {run_id} attempt {attempt}: missing {sorted(remaining)}")
    if nightly:
        windows = [job for job in jobs if job["name"] == "windows-tlc"]
        fuzz = [job for job in jobs if job["name"].startswith("fuzz / ")]
        if len(windows) != 1 or not succeeded(windows[0]):
            raise ValueError(f"run {run_id} attempt {attempt}: missing or unsuccessful windows-tlc")
        if not fuzz or not all(map(succeeded, fuzz)):
            raise ValueError(f"run {run_id} attempt {attempt}: missing or unsuccessful fuzz jobs")


def verify(record, tag, candidate):
    if github(f"commits/refs/tags/{tag}")["sha"] != candidate:
        raise ValueError(f"{tag} does not point to {candidate}")
    for run in record["workflows"]:
        run_id = run["run_id"]
        actual = github(f"actions/runs/{run_id}")
        if run["name"] not in WORKFLOWS:
            raise ValueError(f"unknown workflow {run['name']}")
        expected = {
            "path": WORKFLOWS[run["name"]],
            "name": run["name"],
            "run_attempt": run["attempt"],
            "head_sha": candidate,
            "status": "completed",
            "conclusion": "success",
        }
        for key, value in expected.items():
            if actual[key] != value:
                raise ValueError(f"run {run_id}: expected {key}={value}, got {actual[key]}")
        if run["name"] in ("Soundness audit", "Nightly soundness"):
            nightly = run["name"] == "Nightly soundness"
            checkout = candidate if nightly and actual.get("event") != "schedule" else None
            verify_shards(run_id, run["attempt"], nightly=nightly, checkout=checkout)


if __name__ == "__main__":
    verify(json.loads(Path(sys.argv[1]).read_text()), os.environ["TAG"], os.environ["CANDIDATE"])
