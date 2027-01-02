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
        self.responses = {
            "commits/refs/tags/v1": {"sha": "abc"},
            "actions/runs/42": self.actual,
            "actions/runs/42/attempts/2/jobs?per_page=100": {"jobs": self.jobs},
        }
        api = patch("verify_release_runs.github", side_effect=self.responses.__getitem__)
        api.start()
        self.addCleanup(api.stop)

    def test_exact_attempt(self):
        self.jobs.append({"name": "plan"})
        verify(self.record, "v1", "abc")

    def test_a_failed_build_fails_the_run(self):
        build = {"name": "build", "status": "completed", "conclusion": "success"}
        self.jobs.append(build)
        verify(self.record, "v1", "abc")
        # the shards never start, and GitHub reports the run as failed
        build["conclusion"] = "failure"
        self.actual["conclusion"] = "failure"
        with self.assertRaisesRegex(ValueError, "conclusion=success, got failure"):
            verify(self.record, "v1", "abc")
        self.actual["conclusion"] = "success"
        for job in self.jobs[:18]:
            job["conclusion"] = "skipped"
        with self.assertRaisesRegex(ValueError, "invalid audit job"):
            verify(self.record, "v1", "abc")

    def nightly(self, event="workflow_dispatch"):
        self.run["name"] = "Nightly soundness"
        self.actual.update(name=self.run["name"], path=".github/workflows/nightly-soundness.yml",
                           event=event)
        for job in self.jobs:
            job["name"] = "audit / " + job["name"]
            job["steps"] = [{"name": "Verify audit checkout abc", "status": "completed",
                             "conclusion": "success"}]
        for name in ("windows-tlc", "fuzz / diff", "fuzz / adversarial (override)"):
            self.jobs.append({"name": name, "status": "completed", "conclusion": "success"})

    def test_manual_nightly_requires_windows_and_every_fuzz_job(self):
        self.nightly()
        verify(self.record, "v1", "abc")
        for job in self.jobs[-3:]:
            for status, conclusion in [("completed", "skipped"), ("completed", "failure"),
                                       ("in_progress", None)]:
                with self.subTest(name=job["name"], status=status, conclusion=conclusion):
                    with patch.dict(job, status=status, conclusion=conclusion):
                        with self.assertRaisesRegex(ValueError, "unsuccessful"):
                            verify(self.record, "v1", "abc")

    def test_manual_nightly_rejects_audit_only_retries(self):
        self.nightly()
        del self.jobs[-2:]
        with self.assertRaisesRegex(ValueError, "fuzz jobs"):
            verify(self.record, "v1", "abc")
        self.jobs.pop()
        with self.assertRaisesRegex(ValueError, "windows-tlc"):
            verify(self.record, "v1", "abc")

    def test_nightly_checks_fuzz_jobs_on_later_pages(self):
        self.nightly()
        path = "actions/runs/42/attempts/2/jobs?per_page=100"
        self.jobs.extend({"name": "other"} for _ in range(100 - len(self.jobs)))
        self.responses[path]["total_count"] = 101
        self.responses[path + "&page=2"] = {"jobs": [
            {"name": "fuzz / diff (extra)", "status": "completed", "conclusion": "skipped"},
        ]}
        with self.assertRaisesRegex(ValueError, "fuzz jobs"):
            verify(self.record, "v1", "abc")

    def test_manual_nightly_requires_all_shards_in_one_attempt(self):
        self.nightly()
        verify(self.record, "v1", "abc")
        del self.jobs[1:18]
        with self.assertRaisesRegex(ValueError, "missing"):
            verify(self.record, "v1", "abc")

    def test_manual_nightly_requires_proof_of_the_audited_commit(self):
        self.nightly()
        step = self.jobs[0]["steps"][0]
        for steps in [[], [step | {"name": "Verify audit checkout other"}],
                      [step | {"conclusion": "skipped"}], [step, step]]:
            with self.subTest(steps=steps), self.assertRaisesRegex(ValueError, "unverified checkout"):
                self.jobs[0]["steps"] = steps
                verify(self.record, "v1", "abc")

    def test_scheduled_nightly_rejects_failed_and_duplicate_shards(self):
        self.nightly("schedule")
        verify(self.record, "v1", "abc")
        self.jobs[0]["conclusion"] = "cancelled"
        with self.assertRaisesRegex(ValueError, "invalid audit job"):
            verify(self.record, "v1", "abc")
        self.jobs[0] = self.jobs[1]
        with self.assertRaisesRegex(ValueError, "invalid audit job"):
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
