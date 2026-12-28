"""Cancel unfinished pull_request runs for one closed or merged PR."""

import json
import os
from dataclasses import dataclass
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

ACTIVE = ("requested", "waiting", "pending", "queued", "in_progress")


@dataclass(frozen=True)
class ClosedPullRequest:
    number: int
    repository: str | None
    branch: str
    sha: str

    @classmethod
    def from_event(cls, event):
        pr = event["pull_request"]
        if event["action"] != "closed" or pr["state"] != "closed":
            raise ValueError("expected a closed pull request")
        head = pr["head"]
        return cls(pr["number"], (head["repo"] or {}).get("full_name"), head["ref"], head["sha"])

    def owns(self, run):
        if run["event"] != "pull_request" or run["status"] not in ACTIVE:
            return False
        links = run.get("pull_requests")
        if links:
            return any(link["number"] == self.number for link in links)
        # fork runs can have an explicit empty list; a missing field is not evidence
        return (links == [] and bool(self.repository and self.branch and self.sha)
                and (run.get("head_repository") or {}).get("full_name") == self.repository
                and run.get("head_branch") == self.branch and run.get("head_sha") == self.sha)


def github(path, method="GET"):
    url = f"{os.environ['GITHUB_API_URL']}/repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs{path}"
    headers = {"Authorization": f"Bearer {os.environ['GH_TOKEN']}",
               "Accept": "application/vnd.github+json"}
    with urlopen(Request(url, method=method, headers=headers), timeout=30) as response:
        if method == "GET":
            return json.load(response)["workflow_runs"]


def active_runs():
    for status in ACTIVE:
        page = 1
        while True:
            runs = github(f"?event=pull_request&status={status}&per_page=100&page={page}")
            yield from runs
            if len(runs) < 100:
                break
            page += 1


def cancel_closed(pr, current):
    # collect before cancelling so our own writes cannot shift later pages
    ids = {run["id"] for run in active_runs() if run["id"] != current and pr.owns(run)}
    for run_id in sorted(ids):
        try:
            github(f"/{run_id}/cancel", "POST")
            print(f"Requested cancellation of run {run_id} for PR {pr.number}")
        except HTTPError as error:
            if error.code != 409:
                raise
            error.close()
            print(f"Run {run_id} already finished")


if __name__ == "__main__":
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    cancel_closed(ClosedPullRequest.from_event(event), int(os.environ["GITHUB_RUN_ID"]))
