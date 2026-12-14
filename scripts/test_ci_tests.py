"""Selection checks for the CI test runner"""

import io
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

import ci_tests as ci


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
        with patch.object(ci, "listed", return_value=list("abcdef")), \
                redirect_stdout(io.StringIO()) as plan, patch.object(ci, "run_exact") as run:
            ci.main(["plan", "check"])
            ci.main(["run", "check", "2/4"])
        self.assertIn("check 2/4: 2 tests\n  b\n  f\n", plan.getvalue())
        run.assert_called_once_with("check", ["b", "f"], 6, ["--test-threads=1"])
