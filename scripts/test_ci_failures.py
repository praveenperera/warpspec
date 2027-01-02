"""Checks that the tests that failed last are found in job logs and run by name."""

import json
import unittest
from unittest.mock import patch

import ci_failures as last
from ci_tests import ROOT, workspace_at

STAMP = "2027-01-01T10:00:00.0000000Z "
ALIAS = last.Failure("warpspec", "alias", "a::one")


def log(*lines):
    return "".join(f"{STAMP}{line}\n" for line in lines)


CARGO = log("test a::one ... FAILED", "test a::two ... ok",
            "test result: FAILED. 1 passed; 1 failed; finished in 1.00s",
            "error: test failed, to rerun pass `-p warpspec --test alias`",
            "test result: ok. 3 passed; 0 failed; finished in 1.00s",
            "test three - should panic ... FAILED",
            "\x1b[1merror\x1b[0m: test failed, to rerun pass `-p warpspec-gen --lib`",
            "test result: FAILED. 0 passed; 1 failed; finished in 1.00s")


class Logs(unittest.TestCase):
    def test_each_failed_binary_goes_with_the_target_cargo_names(self):
        self.assertEqual(last.failures("test (cli 2/4)", CARGO),
                         [ALIAS, last.Failure("warpspec-gen", None, "three")])

    def test_a_binary_run_without_cargo_names_its_suite(self):
        ran = "+ /w/target/ci-test/build/warpspec/0123456789abcdef/out/{}-0123456789abcdef{}"
        failed = ("test m::case ... FAILED", "test result: FAILED. 0 passed; 1 failed;")
        text = log("+ cargo metadata --locked", ran.format("alias", ""), "test result: ok. 9 passed;",
                   ran.format("warpspec", ""), *failed, ran.format("tlc", " --exact <5 tests> "), *failed)
        self.assertEqual(last.failures("test (cli 1/4)", text),
                         [last.Failure("warpspec", None, "m::case"), last.Failure("warpspec", "tlc", "m::case")])

    def test_the_host_builds_apart_from_the_workspace(self):
        text = log("test m::case ... FAILED", "test result: FAILED. 0 passed; 1 failed;",
                   "error: test failed, to rerun pass `--lib`")
        for job in ("host (unit)", "host (suites)"):
            self.assertTrue(last.JOB.match(job))
            found = last.failures(job, text)
            self.assertEqual(found, [last.Failure("warpspec-host", None, "m::case")])
        self.assertIn("crates/host/Cargo.toml", last.checks(found)[0].command)
        self.assertEqual(last.failures("quick-gate", text),
                         [last.Failure("xtask", None, "m::case")])

    def test_a_binary_that_died_without_a_total_is_not_guessed(self):
        text = CARGO + log("error: test failed, to rerun pass `-p warpspec --test widen`")
        self.assertEqual(last.failures("test (cli 2/4)", text), [])

    def test_removed_suites_are_dropped_and_the_rest_run_by_name(self):
        kept = last.present(workspace_at(ROOT), [
            ALIAS, ALIAS, last.Failure("warpspec", "gone", "x"), last.Failure("gone", None, "x"),
            last.Failure("warpspec", "alias", "a::two")])
        self.assertEqual([c.command[-7:] for c in last.checks(kept)],
                         [("warpspec", "--test", "alias", "--", "--exact", "a::one", "a::two")])


class Runs(unittest.TestCase):
    def found(self, runs, jobs):
        def github(path, *_):
            if path.startswith("workflows/"):
                return json.dumps({"workflow_runs": [
                    {"id": i, "conclusion": c, "head_repository": {"full_name": repo}}
                    for i, c, repo in runs]})
            if path.endswith("/logs"):
                return CARGO
            run = int(path.split("/")[1])
            return "\n".join(json.dumps({"id": 1, "name": n, "conclusion": c})
                             for n, c in jobs[run])
        with patch.object(last, "github", side_effect=github):
            return last.last_failures("me/repo", "topic", 9)

    def test_a_cancelled_run_without_failures_does_not_hide_the_one_before(self):
        runs = [(9, None, "me/repo"), (8, "cancelled", "me/repo"), (7, "failure", "me/repo")]
        jobs = {8: [("test (cli 2/4)", "cancelled")],
                7: [("windows (tlc)", "failure"), ("test (cli 2/4)", "failure")]}
        self.assertIn(ALIAS, self.found(runs, jobs))

    def test_a_green_run_or_another_repository_ends_or_skips_the_search(self):
        failed = {7: [("test (cli 2/4)", "failure")]}
        self.assertEqual(self.found([(8, "success", "me/repo"), (7, "failure", "me/repo")], failed), [])
        self.assertEqual(self.found([(7, "failure", "fork/repo")], failed), [])


if __name__ == "__main__":
    unittest.main()
