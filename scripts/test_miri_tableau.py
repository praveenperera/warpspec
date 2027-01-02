"""Checks that the Miri runner cannot pass over a test it did not run"""

import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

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

    def step(self, names, results=None):
        """The script's own exit status and output, with a `cargo` that answers as `FakeMiri`"""
        with tempfile.TemporaryDirectory() as directory:
            cargo = Path(directory) / "cargo"
            cargo.write_text(
                f"#!{sys.executable}\nimport json, sys\n"
                f"sys.path.insert(0, {str(Path(__file__).parent)!r})\n"
                "from test_miri_tableau import FakeMiri\n"
                f"names, results = json.loads({json.dumps([names, results or {}])!r})\n"
                f"assert sys.argv[1:{len(miri.MIRI)}] == {list(miri.MIRI[1:])!r}\n"
                f"status, output = FakeMiri(names, results)(*sys.argv[{len(miri.MIRI)}:])\n"
                "print(output)\nsys.exit(status)\n")
            cargo.chmod(0o755)
            env = dict(os.environ, PATH=f"{directory}{os.pathsep}{os.environ['PATH']}")
            done = subprocess.run([sys.executable, miri.__file__], env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return done.returncode, done.stdout

    @unittest.skipIf(os.name == "nt", "the stand-in cargo is a script with a shebang")
    def test_the_step_fails_on_a_dropped_duplicated_or_failing_test(self):
        others = len(self.names) - 1
        status, output = self.step(self.names)
        self.assertEqual(status, 0, output)
        self.assertIn(f"3 of {len(self.names)} tests", output)
        for label, names, results in [
            ("dropped", self.names, {"a::one": (0, SUMMARY.format("ok", 0, 0, 0, others + 1))}),
            ("run twice", self.names, {"a::one": (0, SUMMARY.format("ok", 2, 0, 0, others - 1))}),
            ("listed twice", [*self.names, "a::one"], {}),
            ("failing", self.names, {"a::one": (101, SUMMARY.format("FAILED", 0, 1, 0, others))}),
        ]:
            with self.subTest(label):
                status, output = self.step(names, results)
                self.assertEqual(status, 1, output)
                self.assertIn("a::one" if results else "duplicate test name", output)


if __name__ == "__main__":
    unittest.main()
