"""Two checkouts that share a target folder each give the program of their own sources"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("build_checkout.sh")


def package(folder: Path, name: str, source: str, text: str, tables: str = "") -> None:
    (folder / "src").mkdir(parents=True)
    (folder / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n{tables}')
    (folder / "src" / source).write_text(text)


@unittest.skipIf(sys.platform == "darwin" and not shutil.which("jq"), "macOS has jq only since version 15")
class SharedTarget(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.env = {**os.environ, "CARGO_BUILD_BUILD_DIR": str(self.root / "target"),
                    "CARGO_BUILD_RUSTC_WRAPPER": "", "CARGO_NET_OFFLINE": "true"}
        # both are written before either is built, as a checkout and an archive of its parent are
        for commit in ("parent", "head"):
            home = self.root / commit
            package(home, "warpspec", "main.rs", 'fn main() { print!("{}", part::COMMIT) }\n',
                    '[dependencies]\npart = { path = "crates/part" }\n[workspace]\nexclude = ["crates/part"]\n')
            package(home / "crates/part", "part", "lib.rs", f'pub const COMMIT: &str = "{commit}";\n')
            subprocess.run(["cargo", "generate-lockfile"], cwd=home, env=self.env, check=True, capture_output=True)

    def build(self, commit: str, **env: str) -> subprocess.CompletedProcess:
        return subprocess.run([SCRIPT, self.root / commit, self.root / "target", self.root / f"{commit}.bin"],
                              env=self.env | env, capture_output=True, text=True)

    def test_each_program_holds_its_own_sources(self) -> None:
        # a folder that cargo did not make, which `cargo clean --target-dir` refuses
        (self.root / "target").mkdir()
        for commit in ("parent", "head", "parent"):
            built = self.build(commit)
            self.assertEqual(built.returncode, 0, built.stderr)
            self.assertEqual(subprocess.check_output([self.root / f"{commit}.bin"], text=True), commit)

    def test_a_crate_of_another_checkout_is_refused(self) -> None:
        self.assertEqual(self.build("parent").returncode, 0)
        tools = self.root / "tools"
        tools.mkdir()
        (tools / "cargo").write_text(
            f'#!/bin/sh\n[ "$1" = clean ] && exit 0\nexec "{shutil.which("cargo")}" "$@"\n')
        (tools / "cargo").chmod(0o755)
        mixed = self.build("head", PATH=f"{tools}{os.pathsep}{os.environ['PATH']}")
        self.assertEqual(mixed.returncode, 1, mixed.stderr)
        self.assertRegex(mixed.stderr, "cargo reused crates of another build .*: part, warpspec")
        self.assertFalse((self.root / "head.bin").exists())


if __name__ == "__main__":
    unittest.main()
