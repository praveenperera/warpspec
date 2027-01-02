"""Checks that durations are read from job logs as the tests really ran."""

import unittest

import ci_timings

HASH = "0123456789abcdef"


def log(*lines):
    return "".join(f"2027-01-01T10:00:{at:04.1f}000000Z {text}\n" for at, text in lines)


class Durations(unittest.TestCase):
    def test_each_finished_test_starts_the_next_listed_one(self):
        text = log((0, "running 4 tests"), (2, "test a ... ok"), (3, "test c ... ignored"),
                   (7, "test d ... ok"), (9, "test b ... ok"),
                   (9, "test result: ok. 3 passed; 0 failed; finished in 9.00s"))
        self.assertEqual(ci_timings.test_seconds(text, 2), {"a": 2, "b": 9, "d": 4})

    def test_one_thread_measures_from_the_test_before(self):
        text = log((1, "running 2 tests"), (4, "test a ... ok"), (10, "test b - should panic ... ok"),
                   (10, "test result: ok. 2 passed; 0 failed; finished in 9.00s"),
                   (12, "running 1 test"), (13, "test c ... ok"),
                   (13, "test result: ok. 1 passed; 0 failed; finished in 1.00s"))
        self.assertEqual(ci_timings.test_seconds(text, 1), {"a": 3, "b": 6, "c": 1})

    def test_a_failed_test_keeps_its_recorded_time(self):
        text = log((0, "running 3 tests"), (2, "test a ... ok"), (3, "test b ... FAILED"), (4, "test c ... FAILED"),
                   (4, "test result: FAILED. 1 passed; 2 failed; finished in 4.00s"))
        measured = ci_timings.test_seconds(text, 1)
        self.assertEqual(measured, {"a": 2})
        self.assertEqual(ci_timings.unmeasured(text, measured, {"a": 50, "b": 60, "gone": 70}), {"b": 60})

    def test_suites_take_their_own_totals_and_unit_tests_take_none(self):
        text = log((0, f"\x1b[1m\x1b[92m     Running\x1b[0m unittests src/main.rs (target/warpspec-{HASH})"),
                   (1, f"\x1b[1m\x1b[92m     Running\x1b[0m tests/alias.rs (target/alias-{HASH})"),
                   (1, "test result: ok. 9 passed; 0 failed; finished in 1.00s"),
                   (9, "test result: ok. 2 passed; 0 failed; finished in 7.25s"))
        self.assertEqual(ci_timings.suite_seconds(text), {"alias": 7.25})

    def test_suites_of_a_shared_build_are_read_too(self):
        text = log((0, "+ cargo metadata --locked --no-deps"),
                   (1, f"+ /w/target/ci-test/build/warpspec/{HASH}/out/alias-{HASH}"),
                   (3, "test result: ok. 9 passed; 0 failed; finished in 2.00s"),
                   (3, f"+ /w/target/ci-test/build/warpspec/{HASH}/out/warpspec-{HASH}"),
                   (9, "test result: ok. 2 passed; 0 failed; finished in 6.00s"))
        self.assertEqual(ci_timings.suite_seconds(text), {"alias": 2})

    def test_a_platform_job_gives_the_time_of_each_of_its_units(self):
        text = log((0, rf"     Running unittests src\main.rs (target\ci-test\warpspec-{HASH}.exe)"),
                   (2, "test result: ok. 2 passed; 0 failed; finished in 2.00s"),
                   (2, rf"     Running tests\dfid.rs (target\ci-test\dfid-{HASH}.exe)"),
                   (3, "test result: ok. 2 passed; 0 failed; finished in 0.00s"),
                   (4, rf"+ D:\a\target\ci-test\tlc-{HASH}.exe --exact <5 tests> "),
                   (9, "test result: ok. 5 passed; 0 failed; finished in 5.00s"))
        units = ["dfid", "tlc 2/3", "warpspec unit tests"]
        self.assertEqual(ci_timings.platform_seconds(text, units),
                         {"dfid": 0.01, "tlc 2/3": 5, "warpspec unit tests": 2})
        with self.assertRaises(SystemExit):
            ci_timings.platform_seconds(text, ["dfid", "tlc 2/3", "alias"])


if __name__ == "__main__":
    unittest.main()
