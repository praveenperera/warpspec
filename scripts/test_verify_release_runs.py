import unittest
from unittest.mock import patch

from verify_release_runs import verify


class ReleaseRuns(unittest.TestCase):
    def setUp(self):
        self.run = {"name": "Soundness audit", "run_id": 42, "attempt": 2}
        self.record = {"workflows": [self.run]}
        self.actual = {
            "name": self.run["name"], "path": ".github/workflows/soundness-audit.yml",
            "run_attempt": 2, "head_sha": "abc", "status": "completed", "conclusion": "success",
        }
        self.jobs = [
            {"name": f"test (soundness_audit {i}/18)", "status": "completed", "conclusion": "success"}
            for i in range(1, 19)
        ]
        responses = {
            "commits/refs/tags/v1": {"sha": "abc"},
            "actions/runs/42": self.actual,
            "actions/runs/42/attempts/2/jobs?per_page=100": {"jobs": self.jobs},
        }
        api = patch("verify_release_runs.github", side_effect=responses.__getitem__)
        api.start()
        self.addCleanup(api.stop)

    def test_exact_attempt(self):
        self.jobs.append({"name": "plan"})
        verify(self.record, "v1", "abc")

    def test_wrong_workflow(self):
        self.actual["path"] = ".github/workflows/ci.yml"
        with self.assertRaises(ValueError):
            verify(self.record, "v1", "abc")

    def test_incomplete_attempt(self):
        for conclusion in ["skipped", "cancelled", "failure"]:
            self.jobs[0]["conclusion"] = conclusion
            with self.assertRaises(ValueError):
                verify(self.record, "v1", "abc")
        self.jobs[0] = self.jobs[1]
        with self.assertRaises(ValueError):
            verify(self.record, "v1", "abc")
        self.jobs.pop()
        with self.assertRaises(ValueError):
            verify(self.record, "v1", "abc")
