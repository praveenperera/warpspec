from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import time
import unittest
from fnmatch import fnmatch
from pathlib import Path

import ci_mtimes
from ci_impact import Workspace

LOW = "pub fn low() -> u32 {\n    1\n}\n"
TOP = """pub fn top() -> u32 {
    low::low() + include_str!("../data/extra.txt").len() as u32
}

#[test]
fn sums() {
    assert_eq!(top(), 1);
}
"""


class Checkouts(unittest.TestCase):
    """Each checkout is a new clone beside the last one's target folder, as on a runner"""

    def setUp(self):
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.origin = self.tmp / "origin"
        self.origin.mkdir()
        self.git("init", "-q", "-b", "master")
        self.write("Cargo.toml", '[workspace]\nmembers = ["low", "top"]\nresolver = "2"\n')
        self.write(".gitignore", "target/\n")
        self.write("low/Cargo.toml", '[package]\nname = "low"\nversion = "0.1.0"\nedition = "2024"\n')
        self.write("low/src/lib.rs", LOW)
        self.write("top/Cargo.toml", '[package]\nname = "top"\nversion = "0.1.0"\nedition = "2024"\n'
                                     'build = "build.rs"\n[dependencies]\nlow = { path = "../low" }\n')
        self.write("top/build.rs", 'fn main() {\n    println!("cargo::rerun-if-changed=models");\n'
                                   '    let n = std::fs::read_dir("models").unwrap().count();\n'
                                   '    println!("cargo::rustc-env=MODELS={n}");\n}\n')
        self.write("top/models/a.txt", "")
        self.write("top/models/b.txt", "")
        self.write("top/data/extra.txt", "")
        self.write("top/src/lib.rs", TOP)
        self.write("top/src/part.rs", "")
        self.first = self.commit("2030-01-01T00:00:00Z")

    def git(self, *args, **env):
        return subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                               "-c", "commit.gpgsign=false", *args], cwd=self.origin, check=True,
                              capture_output=True, text=True, env={**os.environ, **env}).stdout.strip()

    def write(self, path, text):
        (self.origin / path).parent.mkdir(parents=True, exist_ok=True)
        (self.origin / path).write_text(text)

    def commit(self, date):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "Change", GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
        return self.git("rev-parse", "HEAD")

    def checkout(self, commit, name="repo"):
        """A new clone of `commit` at the path of the last, which keeps only target and the record"""
        repo, kept = self.tmp / name, self.tmp / "kept"
        if (repo / "target").exists():
            (repo / "target").rename(kept)
        shutil.rmtree(repo, ignore_errors=True)
        subprocess.run(["git", "clone", "-q", str(self.origin), str(repo)], check=True)
        subprocess.run(["git", "checkout", "-q", commit], cwd=repo, check=True)
        if kept.exists():
            kept.rename(repo / "target")
        return repo

    def keep(self, repo):
        return ci_mtimes.keep(repo, self.tmp / "record.json", time.time_ns())

    def cargo(self, repo, *args):
        """Whether `cargo args` passes, and the crates it compiled"""
        env = {k: v for k, v in os.environ.items() if not k.startswith(("CARGO", "RUST"))}
        # no config of this machine: a compiler cache or a shared folder would hide a rebuild
        home = self.tmp / "home"
        home.mkdir(exist_ok=True)
        env |= {"CARGO_HOME": str(home), "CARGO_INCREMENTAL": "0", "CARGO_TERM_COLOR": "never"}
        if rustup := os.environ.get("RUSTUP_HOME"):
            env["RUSTUP_HOME"] = rustup
        ran = subprocess.run(["cargo", *args, "--offline"], cwd=repo, env=env, capture_output=True, text=True)
        built = {line.split()[1] for line in ran.stderr.splitlines() if line.split()[:1] == ["Compiling"]}
        return ran.returncode == 0, built

    def built(self, commit, *args):
        repo = self.checkout(commit)
        self.keep(repo)
        return self.cargo(repo, *(args or ("test",)))

    def test_a_new_checkout_of_the_same_sources_compiles_nothing(self):
        self.assertEqual(self.built(self.first), (True, {"low", "top"}))
        self.assertEqual(self.built(self.first), (True, set()))
        # the control: without the record, a checkout makes every crate stale
        self.assertEqual(self.cargo(self.checkout(self.first), "test"), (True, {"low", "top"}))

    def test_a_line_changed_on_an_older_branch_fails_its_test(self):
        self.assertEqual(self.built(self.first), (True, {"low", "top"}))
        self.write("low/src/lib.rs", LOW.replace("1", "2"))
        older = self.commit("2001-01-01T00:00:00Z")
        self.assertEqual(self.built(older), (False, {"low", "top"}))

    def test_a_crate_the_last_build_left_out_is_not_fresh(self):
        """The one this record exists for: one old time for every known file passes here"""
        self.assertEqual(self.built(self.first), (True, {"low", "top"}))
        self.write("top/src/lib.rs", TOP.replace("top(), 1", "top(), 3"))
        second = self.commit("2030-01-02T00:00:00Z")
        self.assertEqual(self.built(second, "build", "-p", "low"), (True, set()))
        self.assertEqual(self.built(second), (False, {"top"}))

    def test_a_deleted_module_fails_the_build(self):
        self.write("top/src/lib.rs", "mod part;\n" + TOP)
        with_part = self.commit("2030-01-02T00:00:00Z")
        self.assertEqual(self.built(with_part), (True, {"low", "top"}))
        self.git("rm", "-q", "top/src/part.rs")
        self.assertEqual(self.built(self.commit("2030-01-03T00:00:00Z")), (False, {"top"}))

    def test_an_included_file_and_a_watched_folder_count(self):
        self.write("top/src/lib.rs", TOP.replace("top(), 1", 'top() + env!("MODELS").len() as u32, 2')
                   + '\n#[test]\nfn models() {\n    assert_eq!(env!("MODELS"), "2");\n}\n')
        self.assertEqual(self.built(self.commit("2030-01-02T00:00:00Z")), (True, {"low", "top"}))
        self.git("rm", "-q", "top/models/b.txt")
        self.assertEqual(self.built(self.commit("2030-01-03T00:00:00Z")), (False, {"top"}))
        self.write("top/models/b.txt", "")
        self.assertEqual(self.built(self.commit("2030-01-04T00:00:00Z")), (True, {"top"}))
        self.write("top/data/extra.txt", "more")
        self.assertEqual(self.built(self.commit("2030-01-05T00:00:00Z")), (False, {"top"}))

    def test_paths_that_are_not_as_committed_are_new(self):
        repo = self.checkout(self.first)
        old, new = self.keep(repo)
        self.assertEqual((old, new), (0, 17))
        before = (repo / "low/src/lib.rs").stat().st_mtime_ns
        self.assertEqual(self.keep(repo), (17, 0))
        (repo / "top/src/part.rs").write_text("// edited\n")
        (repo / "top/models/c.txt").write_text("")
        self.assertEqual(self.keep(repo), (13, 0))
        self.assertEqual((repo / "low/src/lib.rs").stat().st_mtime_ns, before)
        for path in ("top/src/part.rs", "top/src", "top/models", "top"):
            self.assertGreater((repo / path).stat().st_mtime_ns, before, path)
        self.assertEqual((repo / "top/models/a.txt").stat().st_mtime_ns, before)


class CachedFolders(unittest.TestCase):
    """A crate the workflow leaves out of its cache is compiled again in every pull request"""

    def test_the_cache_holds_the_record_and_every_crate_of_ours(self):
        root = Path(ci_mtimes.__file__).resolve().parents[1]
        text = (root / ".github/workflows/pr-fast-feedback.yml").read_text()
        kept = re.search(r"OWN_CRATES: \|\n((?: {8}.*\n)+)", text)[1].split()
        record = re.search(r"ci_mtimes\.py (\S+)$", text, re.M)[1]
        self.assertIn(record, kept)
        names = set(Workspace(root).packages) - {"fetch-corpus"}
        self.assertGreater(len(names), 20)
        for name in names:
            with self.subTest(name):
                target = "xtask/target" if name == "xtask" else "target"
                self.assertTrue(any(fnmatch(f"{target}/debug/build/{name}", p) for p in kept))


if __name__ == "__main__":
    unittest.main()
