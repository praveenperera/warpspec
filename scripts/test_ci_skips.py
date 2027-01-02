"""Every check CI leaves out of a pull request has a reason and a job that runs it instead"""

import unittest
from dataclasses import replace

import ci_skips as skips


class Skips(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = skips.left_out()
        cls.workflows = skips.read_workflows()

    def problems(self, rows=skips.SKIPS, holes=skips.HOLES, jobs=None, **changed):
        workflows = self.workflows | {f"{k.replace('_', '-')}.yml": v for k, v in changed.items()}
        return list(skips.problems(rows, holes, jobs or self.jobs, workflows))

    def row(self, check):
        return next(skip for skip in skips.SKIPS if skip.check == check)

    def test_every_job_left_out_has_one_row_whose_jobs_run_it(self):
        self.assertEqual(self.problems(), [])
        named = {(job.workflow, job.name or job.job) for job in self.jobs}
        self.assertLessEqual({
            ("ci.yml", "cli 2/4"), ("ci.yml", "generator"), ("ci.yml", "cli 4/4"),
            ("soundness-audit.yml", "rustc-tlc 1/1"), ("soundness-audit.yml", "soundness_audit 18/18"),
            ("release.yml", "upload-assets")}, named)

    def test_the_document_shows_the_tables(self):
        self.assertEqual(skips.documented(skips.DOC.read_text()).strip(), skips.tables().strip(),
                         "run python3 scripts/ci_skips.py --write")

    def test_a_skip_without_a_row_is_a_problem(self):
        for skip in skips.SKIPS:
            held = [job for job in self.jobs if skip.holds(job)]
            found = self.problems([row for row in skips.SKIPS if row != skip])
            self.assertEqual(len(found), len(held), skip.check)
            self.assertTrue(all("skipped without a reason" in text for text in found))
        new = skips.Job("ci.yml", "tests", "new-part")
        self.assertEqual(self.problems(rows=[replace(row, holds=lambda job, holds=row.holds:
                                                     job != new and holds(job))
                                             for row in skips.SKIPS], jobs=self.jobs | {new}),
                         ["ci.yml tests new-part: skipped without a reason"])

    def test_a_check_in_no_workflow_has_to_be_listed(self):
        found = self.problems(holes=[h for h in skips.HOLES if h.check != "CUDA suite"])
        self.assertEqual(found, ["warpspec/cuda_matrix: in no job, row or hole, or in two"])

    def test_the_job_and_trigger_that_run_it_instead_exist(self):
        nightly = self.workflows["nightly-soundness.yml"]
        self.assertIn("`rustc` comparison: nightly-soundness.yml does not start on nightly on `master`",
                      self.problems(nightly_soundness=nightly.replace("  schedule:\n", "")))
        called = "uses: ./.github/workflows/soundness-audit.yml\n"
        self.assertIn("Full soundness audit: release.yml soundness-audit does not call "
                      "soundness-audit.yml",
                      self.problems(release=self.workflows["release.yml"].replace(called, "")))
        self.assertIn("Windows suites: ci.yml has no job windows",
                      self.problems(ci=self.workflows["ci.yml"].replace("\n  windows:\n",
                                                                        "\n  other:\n")))
        self.assertIn("Windows suites: ci.yml does not start on `full-ci` label or push to `master`",
                      self.problems(ci=self.workflows["ci.yml"].replace("'full-ci'", "'other'")))
        self.assertIn("Trace validation against TLC: fuzztla-nightly.yml has no job tlc-checks",
                      self.problems(fuzztla_nightly=self.workflows["fuzztla-nightly.yml"].replace(
                          "\n  tlc-checks:\n", "\n  other:\n")))


if __name__ == "__main__":
    unittest.main()
