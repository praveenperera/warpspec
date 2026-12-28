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


def verify_shards(run_id, attempt, *, nightly, checkout):
    path = f"actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100"
    jobs = github(path)["jobs"]
    count = RELEASE_ONLY_SHARDED["soundness_audit"]
    remaining = {f"test (soundness_audit {i}/{count})" for i in range(1, count + 1)}
    for job in jobs:
        name = job["name"]
        if nightly:
            name = name.removeprefix("audit / ")
        if not name.startswith("test (soundness_audit "):
            continue
        if name not in remaining or job["status"] != "completed" or job["conclusion"] != "success":
            raise ValueError(f"run {run_id} attempt {attempt}: invalid audit job {name}")
        # head_sha identifies the dispatch commit, not the ref the audit checked out
        if checkout is not None:
            checks = [step for step in job.get("steps", [])
                      if step["name"].startswith("Verify audit checkout ")]
            if (len(checks) != 1 or checks[0]["name"] != f"Verify audit checkout {checkout}"
                    or checks[0]["status"] != "completed" or checks[0]["conclusion"] != "success"):
                raise ValueError(f"run {run_id} attempt {attempt}: unverified checkout for {name}")
        remaining.remove(name)
    if remaining:
        raise ValueError(f"run {run_id} attempt {attempt}: missing {sorted(remaining)}")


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
