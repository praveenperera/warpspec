"""A job without its dependency cache says so in its summary"""

from __future__ import annotations

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("ci_cold_cache.sh")


class ColdCache(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.summary = self.root / "summary"

    def report(self, gh: str) -> str:
        command = self.root / "gh"
        command.write_text(f"#!/bin/sh\n{gh}\n")
        command.chmod(0o755)
        self.summary.write_text("")
        done = subprocess.run([SCRIPT, "quick-gate", self.root / "target"], capture_output=True, text=True,
                              env={"PATH": f"{self.root}{os.pathsep}{os.environ['PATH']}",
                                   "GITHUB_REPOSITORY": "owner/name", "GITHUB_STEP_SUMMARY": str(self.summary)})
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.assertEqual(bool(done.stdout), bool(self.summary.read_text()))
        return self.summary.read_text()

    def test_a_missing_cache_is_named_with_the_size_of_all(self) -> None:
        text = self.report('[ "$2" = repos/owner/name/actions/cache/usage ] && echo "10.6 GB"')
        self.assertIn("No cache for quick-gate,", text)
        self.assertIn("take 10.6 GB,", text)

    def test_a_size_github_does_not_give_fails_nothing(self) -> None:
        for gh in ("exit 1", "true"):
            self.assertIn("take an unknown size,", self.report(gh))

    def test_a_restored_cache_says_nothing(self) -> None:
        (self.root / "target").mkdir()
        self.assertEqual(self.report("exit 1"), "")


if __name__ == "__main__":
    unittest.main()
