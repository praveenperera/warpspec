"""Selection checks for the CI test runner"""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

import ci_tests as ci


class LinuxJobs(unittest.TestCase):
    def test_tlc_shards_and_widen_run_outside_cli(self):
        with redirect_stdout(io.StringIO()) as output:
            ci.main(["matrix"])
        jobs = json.loads(output.getvalue().removeprefix("matrix="))["include"]
        self.assertEqual([job["part"] for job in jobs],
                         ["crates", "cli", "cache_eviction", "widen", "xtask",
                          *["check"] * 6, *["tlc"] * 3])
        suites = ["alias", "check", "cache_eviction", "soundness_audit", "tlc", "widen"]
        with patch.object(ci, "cli_suites", return_value=suites), patch.object(ci, "cargo") as cargo:
            ci.main(["run", "cli"])
            cargo.assert_called_once_with("test", "--locked", "-p", "warpspec", "--bins",
                                          "--test", "alias")
            cargo.reset_mock()
            ci.main(["run", "widen"])
            cargo.assert_called_once_with("test", "--locked", "-p", "warpspec", "--test", "widen")
        shards = [job["shard"] for job in jobs if job["part"] == "tlc"]
        self.assertEqual(shards, ["1/3", "2/3", "3/3"])
        names = list("abcdefg")
        with patch.object(ci, "listed", return_value=names), patch.object(ci, "run_exact") as run, \
                redirect_stderr(io.StringIO()):
            for i, shard in enumerate(shards):
                ci.main(["run", "tlc", shard])
                run.assert_called_once_with("tlc", names[i::3], len(names), [])
                run.reset_mock()


class WindowsShards(unittest.TestCase):
    def matrix(self, *args):
        with redirect_stdout(io.StringIO()) as output:
            ci.main(["windows-matrix", *args])
        key, value = output.getvalue().split("=", 1)
        self.assertEqual(key, "windows_matrix")
        return json.loads(value)

    def test_pull_request_runs_core_and_one_smoke_job(self):
        self.assertEqual(self.matrix("--pull-request"), [
            {"name": "core", "part": "core", "save": True},
            {"name": "tlc", "part": "tlc", "save": False},
        ])

    def test_full_matrix_runs_the_six_planned_shards_once(self):
        core, *jobs = self.matrix()
        self.assertEqual(core, {"name": "core", "part": "core", "save": True})
        self.assertEqual(jobs, [
            {"name": f"tlc {k}/6", "part": "tlc", "shard": f"{k}/6", "save": False}
            for k in range(1, 7)
        ])
        names = list("abcdefghijklm")
        with patch.object(ci, "listed", return_value=names) as listed, \
                patch.object(ci, "run_exact") as run, redirect_stdout(io.StringIO()) as plan, \
                redirect_stderr(io.StringIO()):
            ci.main(["plan", "windows-tlc"])
            listed.assert_called_once_with("tlc")
            for i, job in enumerate(jobs):
                mine = names[i::6]
                ci.main(["run", "windows-tlc", job["shard"], "--", "--quiet"])
                run.assert_called_once_with("tlc", mine, len(names), ["--quiet"])
                run.reset_mock()
                expected = f"tlc {job['shard']}: {len(mine)} tests\n"
                self.assertIn(expected + "".join(f"  {name}\n" for name in mine), plan.getvalue())

    def test_invalid_shards_and_filters_stop_before_listing(self):
        for args in [[], ["bad"], ["0/6"], ["7/6"], ["1/5"], ["1/6", "--", "filter"],
                     ["1/6", "--", "--skip", "a"], ["1/6", "--", "--ignored"]]:
            with self.subTest(args=args), patch.object(ci, "listed") as listed, \
                    redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                ci.main(["run", "windows-tlc", *args])
            self.assertEqual(error.exception.code, 2)
            listed.assert_not_called()

    def test_ignored_tlc_test_fails_the_shard(self):
        with patch.object(ci, "listed", return_value=list("abcdef")), \
                patch.object(ci.subprocess, "Popen") as process, redirect_stdout(io.StringIO()), \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            process.return_value.stdout = [
                "test result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 5 filtered out\n"
            ]
            process.return_value.wait.return_value = 0
            ci.main(["run", "windows-tlc", "1/6"])
        self.assertEqual(error.exception.code, 2)


class WindowsSmoke(unittest.TestCase):
    def test_runs_only_the_named_tests_against_the_full_count(self):
        selected = sorted(ci.WINDOWS_TLC_SMOKE)
        self.assertGreaterEqual(len(selected), 12)
        self.assertFalse(any("real_rustc" in name for name in selected))
        with patch.object(ci, "listed", return_value=selected + ["other"]) as listed, \
                patch.object(ci, "run_exact") as run:
            ci.main(["run", "windows-tlc-smoke"])
            listed.assert_called_once_with("tlc")
            run.assert_called_once_with("tlc", selected, len(selected) + 1, [])

    def test_missing_test_stops_before_execution(self):
        missing, *others = sorted(ci.WINDOWS_TLC_SMOKE)
        with patch.object(ci, "listed", return_value=others), patch.object(ci, "run_exact") as run, \
                redirect_stderr(io.StringIO()) as errors, self.assertRaises(SystemExit):
            ci.main(["run", "windows-tlc-smoke"])
        self.assertIn(missing, errors.getvalue())
        run.assert_not_called()

    def test_smoke_is_not_a_shard_or_a_filtered_run(self):
        for args in [["1/2"], ["--", "--skip", "real_rustc"]]:
            with self.subTest(args=args), redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit):
                ci.main(["run", "windows-tlc-smoke", *args])

    def test_plan_and_shard_agree(self):
        with patch.object(ci, "listed", return_value=list("abcdefgh")), \
                redirect_stdout(io.StringIO()) as plan, patch.object(ci, "run_exact") as run:
            ci.main(["plan", "check"])
            ci.main(["run", "check", "2/6"])
        self.assertIn("check 2/6: 2 tests\n  b\n  h\n", plan.getvalue())
        run.assert_called_once_with("check", ["b", "h"], 8, ["--test-threads=1"])

    def test_affected_audit_shards_and_skips_empty_shards(self):
        import tempfile
        from pathlib import Path

        names = ["a::t1", "a::t2", "b::t1", "c::t1"]
        with tempfile.TemporaryDirectory() as tmp:
            mod_file = Path(tmp) / "modules"
            mod_file.write_text("a\nb\n")
            with patch.object(ci, "listed", return_value=names), \
                    patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()):
                ci.main(["affected-audit", str(mod_file), "1/4"])
                run.assert_called_once_with(
                    "soundness_audit", ["a::t1"], 4, ["--test-threads=2"]
                )
                run.reset_mock()
                ci.main(["affected-audit", str(mod_file), "4/4"])
                run.assert_not_called()
