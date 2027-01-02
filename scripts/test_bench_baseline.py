import os
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("bench_baseline.sh")

CARGO = """#!/bin/sh
case "$1" in
  -V) echo cargo 1 ;;
  build) mkdir -p target/release; cp source target/release/warpspec ;;
  metadata) echo '{"packages":[{"name":"warpspec","version":"1.2.3"}]}' ;;
esac
"""


class BenchBaseline(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.repo = self.tmp / "repo"
        tools = self.tmp / "tools"
        for path in (self.repo, tools, self.tmp / "home"):
            path.mkdir()
        for name, text in {"cargo": CARGO, "rustc": '#!/bin/sh\necho "rustc ${FAKE_RUSTC:-1}"\n',
                           "cc": "#!/bin/sh\necho cc 1\n"}.items():
            (tools / name).write_text(text)
            (tools / name).chmod(0o755)
        self.env = {
            "PATH": f"{tools}:{os.environ['PATH']}", "HOME": str(self.tmp / "home"),
            "RUNNER_TEMP": str(self.tmp), "ImageOS": "ubuntu24", "ImageVersion": "1",
            "CARGO_INCREMENTAL": "0", "GIT_CONFIG_GLOBAL": "/dev/null",
        }
        self.git("init", "-q")
        self.base = self.commit("one", "lto = true")
        self.out = self.tmp / "baseline"

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
            cwd=self.repo, env=self.env, text=True).strip()

    def commit(self, source, profile):
        (self.repo / "source").write_text(source)
        (self.repo / "Cargo.lock").write_text("lock")
        (self.repo / "Cargo.toml").write_text(f"[profile.release]\n{profile}\n\n[package]\n")
        self.git("add", ".")
        self.git("commit", "-qm", source)
        return self.git("rev-parse", "HEAD")

    def run_script(self, *args, **env):
        return subprocess.run([SCRIPT, *args], cwd=self.repo, env=self.env | env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def identity(self, commit, **env):
        result = self.run_script("identity", commit, **env)
        self.assertEqual(result.returncode, 0, result.stdout)
        return result.stdout

    def test_every_build_input_changes_the_identity(self):
        base = self.identity(self.base)
        self.assertEqual(base, self.identity(self.base))
        self.assertIn("lto = true", base)
        for env in ({"FAKE_RUSTC": "2"}, {"ImageVersion": "2"}, {"RUSTFLAGS": "-O"},
                    {"CARGO_PROFILE_RELEASE_LTO": "off"}, {"CARGO_INCREMENTAL": "1"}):
            self.assertNotEqual(base, self.identity(self.base, **env), env)
        self.assertEqual(base, self.identity(self.base, CARGO_TERM_COLOR="always"))
        self.assertNotEqual(base, self.identity(self.commit("two", "lto = true")))
        for above in ("home", "."):
            config = self.tmp / above / ".cargo/config.toml"
            config.parent.mkdir()
            config.write_text("[build]\n")
            self.assertNotEqual(base, self.identity(self.base), above)
            config.unlink()
        self.assertEqual(base, self.identity(self.base))

    def test_only_the_exact_build_verifies(self):
        other = self.commit("two", "lto = true")
        built = self.run_script("build", self.base, self.out)
        self.assertEqual(built.returncode, 0, built.stdout)
        self.assertEqual((self.out / "warpspec").read_text(), "one")
        self.assertEqual((self.out / "version").read_text(), "1.2.3\n")
        verify = lambda commit, **env: self.run_script("verify", commit, self.out, **env).returncode
        self.assertEqual(verify(self.base), 0)
        self.assertNotEqual(verify(other), 0)
        self.assertNotEqual(verify(self.base, FAKE_RUSTC="2"), 0)
        (self.out / "warpspec").write_text("two")
        self.assertNotEqual(verify(self.base), 0)


if __name__ == "__main__":
    unittest.main()
