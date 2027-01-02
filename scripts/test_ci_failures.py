"""Checks that the tests that failed last are found in job logs and run by name."""

import contextlib
import io
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import ci_failures as last
import ci_tests as ci
from ci_impact import Target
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
        self.assertEqual(last.failures("quick-gate", text),
                         [last.Failure("xtask", None, "m::case")])

    def test_a_binary_that_died_without_a_total_is_not_guessed(self):
        text = CARGO + log("error: test failed, to rerun pass `-p warpspec --test widen`")
        self.assertEqual(last.failures("test (cli 2/4)", text), [])


class Present(unittest.TestCase):
    """A test that is gone is dropped with a notice, so it cannot fail every later run"""

    def kept(self, *found):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            kept = last.present(workspace_at(ROOT), found)
        return kept, out.getvalue()

    def test_tests_in_every_kind_of_source_are_found(self):
        found = [last.Failure(*entry) for entry in (
            ("warpspec-lir", "diff_fuzz", "deep_select_chain_uses_constant_stack"),
            ("warpspec-modules", None, "causal_order::tests::a_time_past_the_hosts_lines_is_refused"),
            # written by a macro, whose module and cases two calls name
            ("warpspec", "soundness_audit",
             "exit_codes::errors_exit_with_tlc_s_code_for_their_raiser_and_mode::action_property_assert"))]
        self.assertEqual(self.kept(*found, found[0]), (found, ""))

    def test_removed_tests_suites_and_packages_are_dropped(self):
        for gone in (last.Failure("warpspec", "gone", "x"), last.Failure("gone", None, "x"),
                     last.Failure("warpspec-lir", "diff_fuzz", "a_test_nobody_wrote"),
                     last.Failure("warpspec-lir", "diff_fuzz", "moved::deep_select_chain_uses_constant_stack")):
            kept, said = self.kept(gone)
            self.assertEqual(kept, [])
            self.assertIn(f"::notice::{gone} failed last", said)


class Commands(unittest.TestCase):
    """Each test runs as in the job of ci.yml that holds it"""

    WORKFLOW = (ROOT / ".github/workflows/ci.yml").read_text()

    def test_a_library_is_built_with_the_features_of_its_job(self):
        for package, part in (("warpspec-lir", "crates-lir"), ("warpspec-gen", "crates-gen"), ("warpspec-abi", "crates")):
            with patch.object(ci, "cargo") as ran, patch.object(ci, "keep_cache"):
                ci.run(part, None, [], False)
            job = list(ran.call_args.args)
            self.assertEqual(list(ci.job_command(Target(package, None)).cargo), [*job, "--lib"])
            self.assertEqual(list(ci.job_command(Target(package, "x")).cargo), [*job, "--test", "x"])
        self.assertIn("warpspec-lir/runner", ci.job_command(Target("warpspec-lir", None)).cargo)

    def test_xtask_runs_without_the_profile_of_the_other_jobs(self):
        with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE="ci-test"):
            self.assertIn("ci-test", ci.job_command(Target("warpspec-abi", None)).cargo)
            self.assertEqual(ci.job_command(Target("xtask", "verify")).cargo, (*ci.XTASK_COMMAND, "--test", "verify"))

    def test_suites_of_the_command_keep_their_threads_and_cache(self):
        with patch.dict(os.environ, WARPSPEC_TEST_CACHE_DIR="/tmp/cache"):
            command = ci.job_command(Target("warpspec", "cache_eviction")).exactly(["a", "b"])
        self.assertEqual(command[:3], ("env", f"WARPSPEC_TEST_CACHE_DIR={Path('/tmp/cache').resolve()}/cache_eviction", "cargo"))
        self.assertEqual(command[-5:], ("--", "--exact", "a", "b", "--test-threads=1"))
        self.assertIn("--bins", ci.job_command(Target("warpspec", None)).cargo)

    def test_every_host_target_has_the_features_and_settings_of_its_step(self):
        suites = sorted(p.stem for p in (ROOT / "crates/host/tests").glob("*.rs"))
        for suite in (None, *suites):
            command = ci.job_command(Target("warpspec-host", suite))
            which = ("--test", suite) if suite else ("--lib",)
            self.assertEqual(command.cargo[-len(which):], which)
            self.assertIn(" ".join(("cargo", *command.cargo[:-len(which)])), self.WORKFLOW)
            self.assertEqual(command.env["CARGO_PROFILE_RELEASE_DEBUG"], "0")
            self.assertEqual(command.cache, "host-unit" if suite in {None, "model_abi"} else "host-suites")
        loaded = ci.job_command(Target("warpspec-host", "model_abi"))
        self.assertIn("dynamic,lean,sweep", loaded.cargo)
        self.assertTrue(Path(loaded.env["TLA_SWEEP_MODELS"]).is_file())
        changed = self.WORKFLOW.replace("--features dynamic,lean,sweep", "--features lean")
        self.assertNotIn("dynamic,lean,sweep", ci.host_command(Target("warpspec-host", "model_abi"), changed).cargo)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            ci.host_command(Target("warpspec-host", "gone"), self.WORKFLOW)

    def test_the_job_restores_the_cache_each_command_builds_from(self):
        jobs = ci.workflow_jobs(self.WORKFLOW)

        def caches(job):
            steps = [step for step in re.split(r"^      - ", jobs[job], flags=re.M) if "rust-cache@" in step]
            return {re.search(r"shared-key: (.+)", step)[1]: re.search(
                r"workspaces: (?:\|\n)?((?:.|\n)+?)\n +shared-key", step)[1].split("\n") for step in steps}
        restored = caches("failed-last")
        saved = {**caches("build-linux"), **{key.replace("${{ matrix.part }}", part): value
                 for key, value in caches("host").items() for part in ("suites", "unit")},
                 **{key.replace("${{ matrix.cache }}", cache): value
                    for key, value in caches("tests").items() for cache in ("crates", "xtask")}}
        targets = [Target(package, None) for package in ("warpspec", "warpspec-abi", "warpspec-lir", "warpspec-host", "xtask")]
        needed = {ci.job_command(target).cache for target in (*targets, Target("warpspec-host", "spill"))}
        self.assertEqual(restored.keys(), needed)
        for key in needed:
            self.assertEqual([line.strip() for line in restored[key]], [line.strip() for line in saved[key]], key)
            self.assertIn(f"contains(steps.last.outputs.caches, '\"{key}\"')", jobs["failed-last"])


class Ran(unittest.TestCase):
    """The job passes only when exactly the named tests ran"""

    FOUND = [last.Failure("warpspec-lir", "lower", name) for name in ("one", "two")]

    def outcome(self, *lines, status=0):
        script = f"import sys\nsys.stderr.write({lines[0] + chr(10)!r})\nsys.stderr.flush()\n" \
                 f"print({chr(10).join(lines[1:])!r})\nsys.exit({status})"
        command = ci.JobCommand("c", (), {})
        with patch.object(ci.JobCommand, "exactly", return_value=(sys.executable, "-c", script)), \
                patch.object(last, "job_command", return_value=command), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
            return last.run(self.FOUND), err.getvalue()

    STARTED = "\x1b[1m     Running\x1b[0m tests/lower.rs (target/ci-test/build/warpspec-lir/0123456789abcdef/out/lower-0123456789abcdef)"

    def total(self, passed, failed=0, ignored=0):
        return f"test result: ok. {passed} passed; {failed} failed; {ignored} ignored; 0 measured; 9 filtered out; finished"

    def test_all_named_tests_pass(self):
        self.assertEqual(self.outcome(self.STARTED, self.total(2)), (True, ""))

    def test_a_run_that_is_short_a_test_fails_although_cargo_passed(self):
        for lines, why in (((self.STARTED, self.total(0)), "0 of the 2 named tests ran"),
                           ((self.STARTED, self.total(1)), "1 of the 2 named tests ran"),
                           ((self.STARTED, self.total(1, ignored=1)), "1 were ignored"),
                           ((self.STARTED.replace("warpspec-lir", "warpspec-abi"), self.total(2)), "did not start"),
                           (("    Finished", ""), "did not start")):
            passed, said = self.outcome(*lines)
            self.assertFalse(passed, lines)
            self.assertIn(why, said)

    def test_a_failed_test_fails_the_job(self):
        passed, said = self.outcome(self.STARTED, self.total(1, failed=1), status=101)
        self.assertFalse(passed)
        self.assertIn("exit 101", said)

    def test_the_caches_the_job_needs_are_an_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "output"
            found = [last.Failure("warpspec-lir", "diff_fuzz", "deep_select_chain_uses_constant_stack")]
            with patch.dict(os.environ, GITHUB_OUTPUT=str(output)), patch.object(last, "last_failures", return_value=found), \
                    contextlib.redirect_stdout(io.StringIO()):
                last.main(["find", "me/repo", "topic", "9", f"{tmp}/failed.json"])
            self.assertEqual(output.read_text(), 'found=true\ncaches=["test-crates-ci-test"]\n')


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

    def test_a_job_that_passed_since_ends_the_search_for_its_failures(self):
        runs = [(9, None, "me/repo"), (8, "failure", "me/repo"), (7, "failure", "me/repo")]
        failed = {7: [("test (cli 2/4)", "failure")]}
        # the run in between failed only in failed-last, as it would again if the search went on
        self.assertEqual(self.found(runs, {**failed, 8: [("failed-last", "failure"), ("test (cli 2/4)", "success")]}), [])
        self.assertIn(ALIAS, self.found(runs, {**failed, 8: [("lint", "failure"), ("test (cli 2/4)", "skipped")]}))

    def test_a_green_run_or_another_repository_ends_or_skips_the_search(self):
        failed = {7: [("test (cli 2/4)", "failure")]}
        self.assertEqual(self.found([(8, "success", "me/repo"), (7, "failure", "me/repo")], failed), [])
        self.assertEqual(self.found([(7, "failure", "fork/repo")], failed), [])


if __name__ == "__main__":
    unittest.main()
