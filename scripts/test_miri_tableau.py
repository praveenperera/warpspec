"""Checks that the Miri runner cannot pass over a test it did not run"""

import io
import unittest
from contextlib import redirect_stdout

import miri_tableau as miri

SUMMARY = ("test result: {}. {} passed; {} failed; {} ignored; 0 measured; {} filtered out; "
           "finished in 0.10s\n")


class FakeMiri:
    """Lists `names` and passes each test but the ones `results` answers for"""

    def __init__(self, names, results=None):
        self.names = names
        self.results = results or {}
        self.ran = []

    def __call__(self, *args):
        if args == ("--list",):
            return 0, "   Compiling x\n" + "".join(f"{n}: test\n" for n in self.names) + "\n"
        flag, name = args
        assert flag == "--exact"
        self.ran.append(name)
        return self.results.get(
            name, (0, "running 1 test\n" + SUMMARY.format("ok", 1, 0, 0, len(self.names) - 1)))


def check(run):
    with redirect_stdout(io.StringIO()):
        return miri.check(run, 2)


class MiriTableau(unittest.TestCase):
    names = ["a::one", "m::node_a", "m::nodes_abc", *sorted(miri.TOO_LARGE)]

    def test_runs_every_listed_test_but_the_too_large_ones_once(self):
        run = FakeMiri(self.names)
        self.assertEqual(check(run), [])
        self.assertEqual(sorted(run.ran), ["a::one", "m::node_a", "m::nodes_abc"])

    def test_longest_tests_start_first(self):
        self.assertEqual(miri.selected(self.names), ["m::nodes_abc", "m::node_a", "a::one"])

    def test_a_process_that_did_not_pass_exactly_its_own_test_fails(self):
        others = len(self.names) - 1
        for status, output in [
            (0, SUMMARY.format("ok", 0, 0, 0, others + 1)),
            (0, SUMMARY.format("ok", 0, 0, 1, others)),
            (0, SUMMARY.format("ok", 2, 0, 0, others - 1)),
            (101, SUMMARY.format("FAILED", 0, 1, 0, others)),
            (1, SUMMARY.format("ok", 1, 0, 0, others)),
            (0, ""),
        ]:
            with self.subTest(status=status, output=output):
                self.assertEqual(check(FakeMiri(self.names, {"a::one": (status, output)})),
                                 ["a::one"])

    def test_a_list_it_cannot_trust_stops_the_run(self):
        for names, message in [
            (self.names[:-1], "no tests named"),
            ([*self.names, "a::one"], "duplicate test name"),
            (sorted(miri.TOO_LARGE), "no tests to run"),
        ]:
            with self.subTest(message=message), self.assertRaisesRegex(SystemExit, message):
                check(FakeMiri(names))

    def test_a_failed_listing_stops_the_run(self):
        with self.assertRaisesRegex(SystemExit, "listing the tests failed with exit 101"):
            check(lambda *_: (101, "error: could not compile"))


if __name__ == "__main__":
    unittest.main()
