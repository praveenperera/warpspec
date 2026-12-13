"""Confirm the verified record against the current GitHub tag and workflow attempts."""

import json
import os
import subprocess
import sys
from pathlib import Path


def github(path):
    repo = os.environ["GITHUB_REPOSITORY"]
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/{path}"]))


def verify(record, tag, candidate):
    if github(f"commits/refs/tags/{tag}")["sha"] != candidate:
        raise ValueError(f"{tag} does not point to {candidate}")
    for run in record["workflows"]:
        run_id = run["run_id"]
        actual = github(f"actions/runs/{run_id}")
        expected = {
            "name": run["name"],
            "run_attempt": run["attempt"],
            "head_sha": candidate,
            "status": "completed",
            "conclusion": "success",
        }
        for key, value in expected.items():
            if actual[key] != value:
                raise ValueError(f"run {run_id}: expected {key}={value}, got {actual[key]}")


if __name__ == "__main__":
    verify(json.loads(Path(sys.argv[1]).read_text()), os.environ["TAG"], os.environ["CANDIDATE"])
