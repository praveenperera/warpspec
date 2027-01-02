"""Checks that durations are read from job logs as the tests really ran."""

import unittest

import ci_timings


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

    def test_suites_take_their_own_totals_and_unit_tests_take_none(self):
        text = log((0, "\x1b[1m\x1b[92m     Running\x1b[0m unittests src/main.rs (target/w)"),
                   (1, "\x1b[1m\x1b[92m     Running\x1b[0m tests/alias.rs (target/alias)"),
                   (1, "test result: ok. 9 passed; 0 failed; finished in 1.00s"),
                   (9, "test result: ok. 2 passed; 0 failed; finished in 7.25s"))
        self.assertEqual(ci_timings.suite_seconds(text), {"alias": 7.25})


if __name__ == "__main__":
    unittest.main()
