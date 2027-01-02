"""Selection checks for the CI test runner"""

from __future__ import annotations

import ast
import contextlib
import io
import json
import os
import re
import shlex
import statistics
import subprocess
import sys
import tomllib
import unittest
import tempfile
import textwrap
from collections import defaultdict
from dataclasses import replace
from pathlib import Path
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from types import SimpleNamespace
from unittest.mock import Mock, patch

import ci_impact
import ci_slice
import ci_tests as ci


def binary(suite: str, names: list[str]) -> ci.TestBinary:
    return ci.TestBinary(suite, Path("test-binary"), names)


class Annotations(unittest.TestCase):
    """CI runs Python 3.12 and 3.13, which evaluate an annotation where it stands. 3.14 does not"""

    IMPORT = "from __future__ import annotations"

    def unguarded(self, source):
        tree = ast.parse(source)
        annotated = any(isinstance(node, ast.AnnAssign) or getattr(node, "annotation", None)
                        or getattr(node, "returns", None) for node in ast.walk(tree))
        return annotated and not any(isinstance(node, ast.ImportFrom) and node.module == "__future__"
                                     and any(name.name == "annotations" for name in node.names)
                                     for node in tree.body)

    def test_every_script_with_annotations_defers_them(self):
        paths = sorted((ci.ROOT / "scripts").rglob("*.py"))
        self.assertIn(ci.ROOT / "scripts/ci_tests.py", paths)
        self.assertEqual([str(path.relative_to(ci.ROOT)) for path in paths
                          if self.unguarded(path.read_text())], [], f"add `{self.IMPORT}` to them")

    def test_an_annotation_without_the_import_is_found(self):
        for source in ("def checks() -> Check: ...\n", "def run(check: Check): ...\n",
                       "class Plan:\n    check: Check\n", "def run(*checks: Check): ...\n"):
            self.assertTrue(self.unguarded(source), source)
            self.assertFalse(self.unguarded(f"{self.IMPORT}\n{source}"), source)
        self.assertFalse(self.unguarded("def run(check): ...\n"))


class WorkflowCommands(unittest.TestCase):
    """Each ci_tests.py command of a workflow is one the script accepts"""

    HANDLERS = ("validate", "audit_matrix", "run_fixed", "audit", "matrix", "audit_summary",
                "emit_pr_plan", "quick_pr", "kani_matrix", "miri_plan", "build_linux_bins", "run",
                "run_all", "slice_plan", "run_slice", "slice_units", "script_tests")

    def commands(self):
        for path in sorted((ci.ROOT / ".github/workflows").glob("*.yml")):
            for line in path.read_text().splitlines():
                if found := re.match(r"(?:- )?(?:run: )?(?:out=\$\()?python3 scripts/ci_tests\.py ([^|>]+)",
                                     line.strip()):
                    yield path.name, found[1].strip().removesuffix(")")

    def test_every_command_of_a_workflow_has_a_handler(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "modules").write_text("alias\n")
            values = {"RUNNER_TEMP": tmp, "PART": "cli", "SHARD": "1/2"}
            seen = set()
            for workflow, command in self.commands():
                # ${NAME:+words} stands for its words, as in a run where NAME is set
                command = re.sub(r"\$\{\w+:\+([^}]*)\}", r"\1", command)
                argv = shlex.split(re.sub(r"\$(\w+)", lambda name: values.get(name[1], name[1]), command))
                with contextlib.ExitStack() as stack, redirect_stderr(io.StringIO()) as err:
                    handlers = [stack.enter_context(patch.object(ci, name)) for name in self.HANDLERS]
                    try:
                        ci.dispatch(argv)
                    except SystemExit:
                        self.fail(f"{workflow}: {command}: {err.getvalue()}")
                self.assertEqual(sum(handler.call_count for handler in handlers), 1, command)
                seen.add(argv[0])
        self.assertLessEqual({"validate", "pr-plan", "run", "run-all", "affected-audit", "audit-summary",
                              "kani-matrix", "miri-plan", "build-linux-bins", "quick-pr", "matrix", "slice-plan", "slice", "slice-units",
                              "script-tests"}, seen)

    def test_the_script_tests_do_not_start_themselves(self):
        with patch.dict(os.environ, {ci.SCRIPT_TESTS: "1"}), patch.object(ci, "script_test_classes") as classes, \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            ci.script_tests()
        classes.assert_not_called()

    def test_a_full_batch_is_planned_with_and_without_the_audit(self):
        for extra, audits in (([], 0), (["--include-soundness"], ci.ALL_SHARDED["soundness_audit"])):
            with redirect_stdout(io.StringIO()) as out:
                ci.main(["pr-plan", "--full", *extra])
            plan = dict(line.split("=", 1) for line in out.getvalue().splitlines())
            self.assertEqual(plan["scope"], "full")
            jobs = [job["part"] for job in json.loads(plan["matrix"])["include"]]
            self.assertEqual(jobs.count("soundness_audit"), audits)
            self.assertIn("crates-gen", jobs)


class FastLocal(unittest.TestCase):
    def test_a_slice_that_runs_too_few_tests_is_a_failure(self):
        text = (ci.ROOT / "tests/check.rs").read_text()
        line = text[:text.index("fn spill_to_files_keeps_tlc_counts")].count("\n") + 5
        edit = ci_slice.Edit(text, frozenset({line}), frozenset({line}))
        [check] = [c for c in ci.impact({"tests/check.rs"}, found=ci.slice_of(ci.workspace_at(ci.ROOT), {"tests/check.rs": edit}))
                   if c.name == "slice"]
        self.assertEqual(check.command[-2:], ("--exact", "spill_to_files_keeps_tlc_counts"))
        two = ci.Check("slice", "tests/check", (*check.command, "another"))
        for broken, summary, message in [
            (check, (0, 0, 0, 254), "no tests passed for tests/check"),
            (check, (0, 0, 1, 253), "no tests passed for tests/check"),
            (two, (1, 0, 0, 253), "1 of the 2 tests selected in tests/check ran"),
        ]:
            with patch.object(ci, "libtest_results", return_value=(0, [summary])), \
                    redirect_stderr(io.StringIO()) as log, \
                    patch.dict(os.environ, GITHUB_ACTIONS="false"):
                self.assertFalse(ci.run_checks([broken]))
            self.assertIn(message, log.getvalue())

    def test_a_rust_change_that_runs_no_test_is_a_failure(self):
        for path, message in [("tests/support/harness.rs", None),
                              ("tests/metal_matrix.rs", "no test ran for this change to Rust"),
                              ("new-tool/build.rs", "so nothing says which tests answer for it"),
                              ("new-tool/main.go", None),
                              ("docs/cli.md", None)]:
            with self.subTest(path), patch.object(ci, "changed_since", return_value={path}), \
                    patch.object(ci, "read_edit", return_value=ci_slice.Edit("", frozenset(), frozenset())), \
                    patch.object(ci, "run_checks", return_value=True), \
                    patch.object(ci, "run_static", return_value=True), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()) as log:
                if message:
                    with self.assertRaises(SystemExit):
                        ci.main(["slice", "--base", "master"])
                    self.assertIn(message, log.getvalue())
                else:
                    ci.main(["slice", "--base", "master"])

    def test_a_change_that_reaches_every_job_runs_one_suite_and_needs_the_full_plan(self):
        workspace = ci.workspace_at(ci.ROOT)
        for path in ("tests/support/harness.rs", "tests/support/settled.rs"):
            using = workspace.including(path)
            # all suites share the folder, and some compile none of its files
            self.assertLess(len(using), len(workspace.packages[ci.CLI].suites))
            with redirect_stderr(io.StringIO()) as log:
                [check] = [c for c in ci.impact({path}, found=ci.Slice(handed=(ci.Everything(path),)))
                           if c.name in ci.TEST_CHECKS]
            self.assertIn(f"all suites, run by ci.yml, because {path} can change any job", log.getvalue())
            suite = check.command[check.command.index("--test") + 1]
            self.assertEqual(len(check.command) - 1, check.command.index(suite))
            self.assertIn(ci.Target(ci.CLI, suite), using)
            self.assertLess(ci.part_timings("cli")[suite], 5)
            found = ci.Slice(handed=(ci.Everything(path),))
            with redirect_stderr(io.StringIO()):
                ci.require_answer({path}, found, [check])
                for broken in ("run_host", "run_soundness", "scope"):
                    plan = {**ci.pr_plan(set(), full_batch=True), broken: "no"}
                    with patch.object(ci, "pr_plan", lambda paths, full_batch=False, real=ci.pr_plan, plan=plan:
                                      real(paths, full_batch=True) if full_batch else plan), \
                            self.assertRaises(SystemExit):
                        ci.require_answer({path}, found, [check])
                with self.assertRaises(SystemExit):
                    ci.require_answer({path}, found, [])
                unexplained = ci.Slice(found.parts, found.handed, (ci.Unclaimed("new-tool/build.rs"),))
                with self.assertRaises(SystemExit):
                    ci.require_answer({path, "new-tool/build.rs"}, unexplained, [check])
        # crates/cranelift/tests/support/source.rs stands between this file and its suites
        self.assertIn("warpspec-cranelift",
                      {t.package for t in workspace.including("tests/support/pipeline.rs")})

    def test_script_tests_run_every_class_and_report_a_failure(self):
        classes = ci.script_test_classes()
        self.assertGreaterEqual(classes["test_ci_tests.FastLocal"], 8)
        self.assertEqual(sum(classes.values()), sum(
            len(re.findall(r"^    def test_", path.read_text(), re.M))
            for path in (ci.ROOT / "scripts").glob("test_*.py")))
        done = subprocess.CompletedProcess([], 0, "", "Ran 2 tests in 1s")
        for count, code, passes in [(2, 0, True), (3, 0, False), (2, 1, False)]:
            done.returncode = code
            with patch.object(ci, "script_test_classes", return_value={"a.B": count}), \
                    patch.object(ci.subprocess, "run", return_value=done), \
                    patch.dict(os.environ, {ci.SCRIPT_TESTS: ""}), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                if passes:
                    ci.script_tests()
                else:
                    with self.assertRaises(SystemExit):
                        ci.script_tests()

    def test_the_settings_of_a_job_do_not_reach_the_script_tests(self):
        done = subprocess.CompletedProcess([], 0, "", "Ran 2 tests in 1s")
        job = {ci.SCRIPT_TESTS: "", "WARPSPEC_CARGO_PROFILE": "ci-test", ci.TEST_RUSTC: "1", "CARGO_TERM_COLOR": "always"}
        with patch.object(ci, "script_test_classes", return_value={"a.B": 2}), \
                patch.object(ci.subprocess, "run", return_value=done) as run, \
                patch.dict(os.environ, job), redirect_stdout(io.StringIO()):
            ci.script_tests()
        env = run.call_args.kwargs["env"]
        self.assertEqual({k: v for k, v in env.items() if k.startswith("WARPSPEC_")}, {ci.SCRIPT_TESTS: "1"})
        self.assertEqual(env["CARGO_TERM_COLOR"], "always")

    def slice_plan(self, *paths):
        with patch.object(ci, "changed_since", return_value=set(paths)), \
                patch.object(ci, "read_edit", return_value=ci_slice.Edit("", frozenset(), frozenset())), \
                redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()):
            ci.main(["slice-plan", *(["--base", "master"] if paths else [])])
        return {name for name, value in (line.split("=") for line in out.getvalue().splitlines())
                if json.loads(value)}

    def test_the_slice_job_builds_only_what_the_change_can_alter(self):
        everything, product = {"rust", "product", "grader"}, {"rust", "product"}
        for path, needed in [
            (None, everything), ("src/main.rs", product), ("crates/gen/src/lib.rs", product),
            ("crates/interp/src/eval/closures.rs", product), ("build.rs", product),
            ("tests/support/harness.rs", everything), (".cargo/config.toml", everything),
            ("Cargo.lock", everything), ("Cargo.toml", everything), ("xtask/Cargo.lock", everything),
            ("specs/sentinel/Live.tla", everything), ("specs/sentinel/manifest.json", everything),
            ("xtask/src/sentinel.rs", everything), ("xtask/tests/completion_gate.rs", everything),
            (".github/workflows/pr-fast-feedback.yml", everything),
            ("tests/alias.rs", {"rust"}), ("tests/specs/AliasTrace.tla", {"rust"}),
            ("README.md", set()), ("scripts/ci_timings.py", set()),
            ("scripts/ci_tests.py", set()), (".github/workflows/ci.yml", {"rust"}),
        ]:
            with self.subTest(path):
                self.assertEqual(self.slice_plan(*([path] if path else [])), needed)
        # a file the grader's tests read, beside a change that builds the product
        self.assertEqual(self.slice_plan("src/main.rs", "specs/completion/cases.toml"), everything)

    def test_a_slice_that_builds_the_product_installs_rust(self):
        """Its build steps ask for both, so the install covers them"""
        for grader in (False, True):
            with patch.object(ci, "slice_checks", return_value=iter(())), \
                    patch.object(ci, "reaches_product", return_value=True), \
                    patch.object(ci, "reaches_grader", return_value=grader):
                self.assertEqual(self.slice_plan("README.md"), {"rust", "product", *["grader"] * grader})

    def test_a_changed_workflow_is_held_to_the_workflow_rules(self):
        rules = ("cargo", "xtask", "verify", "workflows")
        ran = []

        def run(command, **_):
            ran.append(tuple(command))
            if ran[-1] == rules:
                raise subprocess.CalledProcessError(1, command)

        for path in sorted((ci.ROOT / ".github/workflows").glob("*.yml")):
            name = path.relative_to(ci.ROOT).as_posix()
            with self.subTest(name), patch.dict(os.environ, WARPSPEC_CARGO_PROFILE="", GITHUB_ACTIONS="false"), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertIn(rules, [check.command for check in ci.impact({name}, quick=True)])
                self.assertIn("rust", self.slice_plan(name))
                with patch.object(ci, "changed_since", return_value={name}), \
                        patch.object(ci, "sliced", return_value=ci.Slice()), \
                        patch.object(ci, "run_static", return_value=True), \
                        patch.object(ci.subprocess, "run", run), self.assertRaises(SystemExit):
                    ci.main(["slice", "--base", "master"])
                self.assertEqual(ran, [rules])
                ran.clear()
        self.assertNotIn(rules, [check.command for check in ci.impact({"README.md"}, quick=True)])

    def test_a_change_to_any_crate_xtask_builds_from_tests_the_grader(self):
        """The crates come from cargo, which checks the planner's own reading of the manifests"""
        links = {}
        for manifest in ("Cargo.toml", "xtask/Cargo.toml"):
            graph = json.loads(subprocess.run(
                ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1",
                 "--manifest-path", manifest],
                cwd=ci.ROOT, check=True, capture_output=True, text=True).stdout)
            links |= {Path(p["manifest_path"]).parent: {
                Path(d["path"]) for d in p["dependencies"]
                if d.get("path") and d["kind"] != "dev" and not d["optional"]} for p in graph["packages"]}
        homes, stack = set(), [ci.ROOT / "xtask"]
        while stack:
            if (home := stack.pop()) not in homes:
                homes.add(home)
                stack += links[home]
        self.assertGreater(len(homes), 5)
        for home in homes:
            with self.subTest(home.name):
                self.assertIn("grader", self.slice_plan(f"{home.relative_to(ci.ROOT)}/src/lib.rs"))

    def test_no_check_runs_a_fixed_test_in_place_of_the_edited_ones(self):
        for path in ("tests/check.rs", "tests/tlc.rs", "crates/gen/src/pipeline/specialize.rs",
                     "crates/interp/src/eval/closures.rs"):
            with redirect_stderr(io.StringIO()):
                tests = [c.command for c in ci.impact({path}) if c.name == "test"]
            self.assertEqual(len(tests), 1, path)
            left_out = ("--", "--skip", ci.ONLY_RUSTC)
            self.assertNotIn("--", tests[0][:-3] if tests[0][-3:] == left_out else tests[0], path)

    def test_only_the_interpreters_own_unit_tests_build_unoptimized_and_they_run_first(self):
        level = ("--config", "profile.dev.package.warpspec-interp.opt-level=0")
        units = ("cargo", "test", *level, "--locked", "--manifest-path", "crates/interp/Cargo.toml",
                 "-p", "warpspec-interp", "--lib")
        edited = {"crates/interp/src/eval/closures.rs", "crates/abi/src/packed.rs",
                  "crates/interp/tests/review.rs", "tests/alias.rs"}
        by_name = ci_slice.Tests(ci.Target("warpspec", "check"), ("a_test",), "a spec")
        with redirect_stderr(io.StringIO()):
            checks = list(ci.slice_checks(edited, ci_slice.Slice((by_name,))))
            commands = [check.command for check in checks]
            self.assertEqual(commands[0], units)
            self.assertEqual([check.owner for check in checks[1:]],
                             ["tests/check", "crates/abi", "crates/interp/tests/review", "tests/alias"])
            self.assertFalse([command for command in commands[1:] if "--config" in command])
            named = ci_slice.Tests(ci.Target("warpspec-interp", None), ("eval::a_test",), "an edited test")
            [only] = ci.slice_checks(set(), ci_slice.Slice((named,)))
            self.assertEqual(only.command, (*units, "--", "--exact", "eval::a_test"))
            # a run that names its profile keeps the level of that profile
            with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE="ci-test"):
                self.assertFalse([c for c in ci.slice_checks(edited, ci_slice.Slice()) if "--config" in c.command])
            self.assertFalse([c for c in ci.quick_checks(ci.workspace_at(ci.ROOT), edited) if "--config" in c.command])

    def test_the_cache_holds_the_unit_tests_as_the_slice_builds_them(self):
        text = (ci.ROOT / ".github/workflows/pr-fast-feedback.yml").read_text()
        [step] = [s for s in text.split("\n      - ") if s.startswith("name: Compile what pull requests start from\n")]
        [line] = re.findall(r"^ +python3 scripts/ci_tests\.py (slice-units .+)$", step, re.M)
        with patch.object(ci.subprocess, "run") as run, redirect_stdout(io.StringIO()):
            ci.dispatch(line.split())
        built = [tuple(call.args[0]) for call in run.call_args_list]
        edited = {f"crates/{crate}/src/lib.rs" for crate in ("gen", "interp", "tableau")}
        with redirect_stderr(io.StringIO()):
            tested = [check.command for check in ci.slice_checks(edited, ci_slice.Slice())]
        self.assertEqual(len(tested), 3)
        self.assertEqual(sorted(built), sorted((*command, "--no-run") for command in tested))
        # a second build of them here would take a level of its own
        self.assertNotRegex(step, r"cargo test .*(-p \S*warpspec-|crates/)")

    def test_the_static_checks_are_those_of_the_quick_gate(self):
        text = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        [gate] = re.findall(r"^  quick-gate:\n(.*?)^  [a-z-]+:\n", text, re.M | re.S)
        # one command a line, with a folded or continued one joined
        gate = re.sub(r"\s*\\?\n\s+", " ", gate).replace('"', "")
        gate = re.sub(r"cargo run --locked --quiet --profile ci-test --manifest-path xtask/Cargo.toml --", "xtask", gate)
        with patch.dict(os.environ, PR_TITLE="A title"):
            checks = [*ci.repository_checks("$BASE_SHA"), *ci.format_checks()]
        self.assertEqual(len(checks), 9)
        for check in checks:
            command = " ".join(check.command).replace("cargo xtask", "xtask").replace("$BASE_SHA..HEAD", "${BASE_SHA}..${HEAD_SHA}")
            self.assertIn(command, gate)
        workflow = (ci.ROOT / ".github/workflows/pr-fast-feedback.yml").read_text()
        [step] = [s for s in workflow.split("\n      - ") if s.startswith("name: Run the tests this change reaches\n")]
        self.assertIn("PR_TITLE: ${{ github.event.pull_request.title }}", step)

    def test_xtask_counts_as_built_only_when_nothing_has_to_be_compiled(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)):
            package = Path(tmp) / "xtask"
            source = package / "src/main.rs"
            source.parent.mkdir(parents=True)
            source.write_text("fn main() {}")
            (package / "Cargo.toml").write_text('[package]\nname = "xtask"\nversion = "0.0.0"\nedition = "2024"\n[workspace]\n')
            env = {k: v for k, v in os.environ.items() if not k.startswith(("CARGO_", "RUST"))}
            build = ("cargo", "build", "--quiet", "--manifest-path", str(package / "Cargo.toml"))
            with patch.dict(os.environ, {**env, "CARGO_TARGET_DIR": str(package / "target")}, clear=True):
                subprocess.run((*build[:2], "--manifest-path", build[-1], "--offline"), check=True, capture_output=True)
                self.assertTrue(ci.xtask_is_built())
                source.write_text('fn main() { println!("new") }')
                self.assertFalse(ci.xtask_is_built())
                # the refused build left nothing that passes for one
                self.assertFalse(ci.xtask_is_built())

    def test_every_static_check_answers_beside_the_tests(self):
        """Each fault is reported, whatever the others and the tests say"""
        script = "import sys; print(sys.argv[1]); sys.exit(int(sys.argv[2]))"

        def fake(name, code):
            return ci.Check(name, "the repository", (sys.executable, "-c", script, f"said by {name}", str(int(code))))

        for tested, faults in ((True, ()), (False, ()), (True, ("a", "c")), (False, ("b",))):
            with patch.object(ci, "changed_since", return_value={"src/main.rs"}), \
                    patch.object(ci, "sliced", return_value=ci_slice.Slice()), \
                    patch.object(ci, "slice_checks", return_value=iter(())), \
                    patch.object(ci, "require_answer"), \
                    patch.object(ci, "run_checks", return_value=tested), \
                    patch.object(ci, "xtask_is_built", return_value=Path("xtask")), \
                    patch.object(ci, "format_checks", return_value=iter(())), \
                    patch.object(ci, "repository_checks",
                                 return_value=iter([fake(name, name in faults) for name in "abc"])), \
                    patch.dict(os.environ, GITHUB_ACTIONS="false"), \
                    redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()) as log:
                with (nullcontext() if tested and not faults else self.assertRaises(SystemExit)):
                    ci.run_slice("base")
            for name in "abc":
                self.assertEqual(f'"check": "{name}"' in log.getvalue(), name in faults)
                self.assertEqual(f"\nsaid by {name}\n" in log.getvalue(), name in faults)
                self.assertIn(f"{'FAILED' if name in faults else 'ok'} {name} ", log.getvalue())

    def test_without_a_current_xtask_only_the_formatting_is_checked(self):
        for paths, ran in (({"xtask/src/lib.rs"}, 3), ({"README.md"}, 0)):
            with patch.object(ci, "xtask_is_built", return_value=None), \
                    patch.object(ci, "run_beside", return_value=True) as run, \
                    redirect_stderr(io.StringIO()) as log:
                self.assertTrue(ci.run_static("base", paths))
            self.assertEqual([call.args[0].name for call in run.call_args_list], ["fmt"] * ran)
            self.assertIn("left to quick-gate in ci.yml", log.getvalue())

    def test_static_checks_start_current_xtask_directly(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)):
            package = Path(tmp) / "xtask"
            source = package / "src/main.rs"
            source.parent.mkdir(parents=True)
            source.write_text("fn main() {}")
            (package / "Cargo.toml").write_text(
                '[package]\nname = "xtask"\nversion = "0.0.0"\nedition = "2024"\n[workspace]\n'
                '[profile.ci-test]\ninherits = "test"\n'
            )
            env = {k: v for k, v in os.environ.items() if not k.startswith(("CARGO_", "RUST", "WARPSPEC_"))}
            for profile in ("", "ci-test"):
                extra = ("--profile", profile) if profile else ()
                merged = {**env, "CARGO_TARGET_DIR": str(package / "target")}
                if profile:
                    merged["WARPSPEC_CARGO_PROFILE"] = profile
                with patch.dict(os.environ, merged, clear=True):
                    subprocess.run(
                        ("cargo", "build", "--manifest-path", str(package / "Cargo.toml"), *extra, "--offline"),
                        check=True, capture_output=True,
                    )
                    with patch.object(ci, "run_beside", return_value=True) as run:
                        self.assertTrue(ci.run_static("base", {"README.md"}))
                    checks = [call.args[0] for call in run.call_args_list]
                    self.assertEqual(len(checks), 6)
                    for check in checks:
                        self.assertNotEqual(check.command[0], "cargo")
                    built = ci.xtask_is_built()
                    self.assertIsInstance(built, Path)
                    self.assertTrue(built.is_file())
                    for check in checks:
                        self.assertEqual(Path(check.command[0]), built)
                    # other callers of xtask_command keep using cargo
                    self.assertEqual(ci.xtask_command("check-arch")[0], "cargo")

    def test_static_checks_refuse_direct_start_when_xtask_is_not_current(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)):
            package = Path(tmp) / "xtask"
            source = package / "src/main.rs"
            source.parent.mkdir(parents=True)
            source.write_text("fn main() {}")
            (package / "Cargo.toml").write_text(
                '[package]\nname = "xtask"\nversion = "0.0.0"\nedition = "2024"\n[workspace]\n'
                '[profile.ci-test]\ninherits = "test"\n'
            )
            env = {k: v for k, v in os.environ.items() if not k.startswith(("CARGO_", "RUST", "WARPSPEC_"))}
            base_env = {**env, "CARGO_TARGET_DIR": str(package / "target")}
            with patch.dict(os.environ, base_env, clear=True):
                subprocess.run(
                    ("cargo", "build", "--manifest-path", str(package / "Cargo.toml"), "--offline"),
                    check=True, capture_output=True,
                )
                built = ci.xtask_is_built()
                self.assertIsInstance(built, Path)
                self.assertTrue(built.is_file())
                # a different unbuilt profile must not reuse the debug binary on disk
                with patch.dict(os.environ, {**base_env, "WARPSPEC_CARGO_PROFILE": "ci-test"}, clear=True):
                    self.assertIsNone(ci.xtask_is_built())
                    with patch.object(ci, "run_beside", return_value=True) as run, \
                            redirect_stderr(io.StringIO()) as log:
                        self.assertTrue(ci.run_static("base", {"xtask/src/main.rs"}))
                    checks = [call.args[0] for call in run.call_args_list]
                    self.assertEqual([c.name for c in checks], ["fmt"] * 3)
                    self.assertTrue(all(Path(c.command[0]) != built for c in checks))
                    self.assertIn("left to quick-gate in ci.yml", log.getvalue())
                    self.assertEqual(ci.xtask_command("check-arch", binary=ci.xtask_is_built())[0], "cargo")
                # modifying source leaves the stale binary on disk, which must not be started directly
                source.write_text('fn main() { println!("stale"); }')
                self.assertTrue(built.is_file())
                self.assertIsNone(ci.xtask_is_built())
                with patch.object(ci, "run_beside", return_value=True) as run, \
                        redirect_stderr(io.StringIO()) as log:
                    self.assertTrue(ci.run_static("base", {"xtask/src/main.rs"}))
                checks = [call.args[0] for call in run.call_args_list]
                self.assertEqual([c.name for c in checks], ["fmt"] * 3)
                self.assertTrue(all(Path(c.command[0]) != built for c in checks))
                self.assertIn("left to quick-gate in ci.yml", log.getvalue())
                self.assertEqual(ci.xtask_command("check-arch", binary=ci.xtask_is_built())[0], "cargo")

    def test_exact_packages_targets_and_filters(self):
        checks = list(ci.impact({
            "crates/gen/src/pipeline/specialize.rs", "crates/gen/src/pipeline/specialize/env.rs",
            "crates/interp/src/eval/closures.rs", "tests/soundness_audit/lazy_apply/stored.rs",
            "crates/host/tests/chaos.rs", "tests/soundness_audit/membership.rs", "scripts/check.py",
        }))
        names = [c.name for c in checks]
        self.assertEqual(names[0], "scripts")
        # a test that can fail answers before the repository rules and clippy
        self.assertLess(max(i for i, n in enumerate(names) if n in {"test", "audit"}),
                        min(i for i, n in enumerate(names) if n in {"check-arch", "clippy"}))
        self.assertEqual([c.owner for c in checks if c.name == "clippy"],
                         ["crates/gen", "crates/host/tests/chaos", "crates/interp", "tests/soundness_audit"])
        tests = [c.command for c in checks if c.name == "test"]
        self.assertEqual([cmd[cmd.index("-p") + 1:] for cmd in tests], [
            ("warpspec-interp", "--lib"),
            ("warpspec-gen", "--lib"),
            ("warpspec-host", "--test", "chaos", "--features", "lean"),
        ])
        self.assertEqual([c.command[2:] for c in checks if c.name == "audit"],
                         [("audit-modules", "lazy_apply", "membership")])
        self.assertIn("ratchets", [c.name for c in checks])
        # a file that reaches every job must not hide the contracts of the source beside it
        wide = [c for c in ci.impact({"docs/schema/check-v1.json", "crates/gen/src/act.rs"}) if c.name == "ratchets"]
        self.assertEqual([c.owner for c in wide], ["crates/gen, crates/interp"])
        script = {c.name for c in ci.impact({"scripts/ci_tests.py"})}
        self.assertFalse({name for name in script if name == "ratchets"})
        quick = list(ci.impact({
            "crates/host/tests/model_abi.rs",
            "crates/gen/src/pipeline/specialize.rs",
        }, base="origin/master", quick=True))
        self.assertNotIn("clippy", [c.name for c in quick])
        self.assertIn(("verify", "kept-tests", "check", "--base", "origin/master"),
                      [c.command[-5:] for c in quick])
        for path in ("src/main.rs", "crates/gen/Cargo.toml", "results/tlc-suite/baseline.tsv"):
            self.assertIn("kept-tests", [c.name for c in ci.impact({path}, base="origin/master")])
        self.assertNotIn("kept-tests", [c.name for c in ci.impact({"docs/cli.md"}, base="origin/master")])
        for path in ("tests/soundness_audit/exit_codes.rs", "results/release-inventory.json",
                     "scripts/ci_test_timings.json"):
            self.assertIn(("verify", "release-inventory"), [c.command[-2:] for c in ci.impact({path})])
        self.assertNotIn("release-inventory", [c.name for c in ci.impact({"src/main.rs"})])
        model_abi_cmds = [c.command for c in quick if c.name == "test" and "model_abi" in c.owner]
        self.assertEqual(len(model_abi_cmds), 1)
        self.assertIn("dynamic,lean", model_abi_cmds[0])

    def test_real_diff_includes_index_worktree_and_untracked_inputs(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)):
            ci.git("init", "-q", "-b", "master")
            for name in ("staged", "unstaged", "changed"):
                (ci.ROOT / name).write_text("before")
            ci.git("add", ".")
            commit = ("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                      "commit", "--no-gpg-sign", "-qm")
            ci.git(*commit, "Add inputs")
            base = ci.head_commit()
            (ci.ROOT / "changed").write_text("after")
            ci.git("add", "changed")
            ci.git(*commit, "Change one input")
            (ci.ROOT / "staged").write_text("after")
            ci.git("add", "staged")
            (ci.ROOT / "unstaged").write_text("after")
            extra = ci.ROOT / "new file"
            extra.write_text("1")
            paths, key = ci.snapshot(base)
            self.assertEqual(paths, {"changed", "staged", "unstaged", "new file"})
            extra.write_text("2")
            self.assertNotEqual(ci.snapshot(base)[1], key)

    def test_only_success_is_reused_and_force_invalidates_a_previous_pass(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, CARGO_TARGET_DIR=tmp), \
                patch.object(ci, "snapshot", return_value=({"README.md"}, "tree")) as tree, \
                patch.object(ci.subprocess, "check_output", return_value=b"version") as version, \
                patch.object(ci, "run_checks", return_value=True) as run, \
                patch.object(ci, "run_beside", return_value=True), \
                redirect_stdout(io.StringIO()) as output:
            ci.main(["fast-local"])
            ci.main(["fast-local"])
            self.assertEqual(run.call_count, 2)
            self.assertIn("reused (unchanged)", output.getvalue())
            tree.return_value = ({"README.md"}, "different")
            ci.main(["fast-local"])
            version.return_value = b"new version"
            ci.main(["fast-local"])
            ci.main(["fast-local", "--paths", "scripts/ci_tests.py"])
            self.assertEqual(run.call_count, 8)
            run.side_effect = [True, False]
            with self.assertRaises(SystemExit):
                ci.main(["fast-local", "--force", "--paths", "scripts/ci_tests.py"])
            run.side_effect = None
            ci.main(["fast-local", "--paths", "scripts/ci_tests.py"])
            self.assertEqual(run.call_count, 12)
            self.assertEqual(output.getvalue().count("reused (unchanged)"), 1)

    def test_a_local_check_of_the_sources_runs_beside_the_tests_and_fails_the_run(self):
        seen = {"beside": [], "tests": []}

        def checks(asked):
            seen["tests"] += [c.name for c in asked]
            return True

        def beside(fails):
            def run(check):
                seen["beside"].append(check.name)
                return check.name != fails
            return run

        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, CARGO_TARGET_DIR=tmp), \
                patch.object(ci, "snapshot", return_value=({"crates/sema/src/lib.rs"}, "tree")), \
                patch.object(ci.subprocess, "check_output", return_value=b"version"), \
                patch.object(ci, "sliced", return_value=ci.Slice()), \
                patch.object(ci, "run_checks", side_effect=checks), \
                patch.object(ci, "require_answer"), \
                redirect_stdout(io.StringIO()) as output:
            for fails in ("kept-tests", "check-arch", "check-internal-ids"):
                with patch.object(ci, "run_beside", side_effect=beside(fails)), self.assertRaises(SystemExit):
                    ci.main(["fast-local"])
            self.assertNotIn("passed", output.getvalue())
            seen = {"beside": [], "tests": []}
            with patch.object(ci, "run_beside", side_effect=beside(None)):
                ci.main(["fast-local"])
        self.assertEqual(sorted(seen["beside"]), ["check-arch", "check-internal-ids", "kept-tests"])
        self.assertLessEqual({"preflight", "test", "ratchets", "clippy"}, set(seen["tests"]))
        self.assertFalse(set(seen["tests"]) & set(ci.SOURCE_CHECKS))
        self.assertIn("fast-local: passed", output.getvalue())

    def test_failure_is_visible_before_next_check_and_does_not_cancel_it(self):
        first = ci.Check("one", "crates/gen", ("fake", "a b"))
        second = ci.Check("two", "scripts/", ("next",))
        with redirect_stderr(io.StringIO()) as log, patch.dict(os.environ, GITHUB_ACTIONS="false"):
            def execute(command, **kwargs):
                if command == first.command:
                    raise subprocess.CalledProcessError(7, command)
                self.assertEqual(command, second.command)
                self.assertEqual(json.loads(log.getvalue().splitlines()[1]), {
                    "owner": "crates/gen", "check": "one", "repro": "fake 'a b'", "exit": 7,
                })

            with patch.object(subprocess, "run", side_effect=execute) as run:
                self.assertFalse(ci.run_checks([first, second]))
                self.assertEqual(run.call_count, 2)

    def test_shard_failure_annotates_and_preserves_status(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()) as out, \
                redirect_stderr(io.StringIO()), patch.dict(os.environ, GITHUB_ACTIONS="true",
                GITHUB_STEP_SUMMARY=str(Path(tmp) / "summary")), \
                patch.object(ci, "run_shard", side_effect=SystemExit(9)):
            with self.assertRaises(SystemExit) as status:
                ci.entrypoint(["run", "soundness_audit", "7/18"])
            self.assertIn("soundness_audit 7/18 --full", (Path(tmp) / "summary").read_text())
            modules = Path(tmp) / "modules"
            modules.write_text("membership\nvalue_order\n")
            self.assertEqual(ci.ci_check(["affected-audit", str(modules), "2/3"]).command[2:],
                             ("audit-modules", "membership", "value_order", "2/3", "--full"))
        self.assertEqual(status.exception.code, 9)
        self.assertIn("::error::", out.getvalue())
        self.assertIn("tests/soundness_audit.rs", out.getvalue())
        self.assertIn("python3 scripts/ci_tests.py run soundness_audit 7/18 --full", out.getvalue())

    def test_a_failed_shell_command_names_its_owner_and_hides_none_after_it(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        report = workflow.split("  REPORT_CHECK: |\n")[1].split("\n\n")[0]
        with tempfile.TemporaryDirectory() as tmp:
            summary = Path(tmp) / "summary"
            env = dict(os.environ, GITHUB_JOB="host", GITHUB_STEP_SUMMARY=str(summary))
            command = "false crates/host --test chaos"
            result = subprocess.run(["bash", "-ec", report + "\n" + command], env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("::error::", result.stdout)
            self.assertIn("failed in crates/host\n\n    false crates/host --test chaos",
                          summary.read_text())

            def step(script):
                return subprocess.run(["bash", "-ec", f"{report}\n{script}"], env=env,
                                      capture_output=True, text=True)
            result = step("set +e\nfalse one\nif [ a = b ]; then true; fi\nsh -c 'exit 7'\necho last")
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stdout.count("::error::"), 2)
            self.assertTrue(result.stdout.endswith("last\n"))
            self.assertEqual(step("set +e\ntrue\necho last").returncode, 0)
            self.assertNotIn("last", step("false\necho last").stdout)

    def test_only_auto_runs_beside_spill_and_every_host_suite_reports(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        report = workflow.split("  REPORT_CHECK: |\n")[1].split("\n\n")[0]
        step = workflow.split("if: matrix.part == 'suites'\n")[1].split("run: |\n")[1].split("\n\n")[0]
        for broken in ("", "spill", "auto", "chaos"):
            with self.subTest(broken=broken), tempfile.TemporaryDirectory() as tmp:
                cargo = Path(tmp) / "cargo"
                # spill and auto wait for each other to start, and spill ends last
                cargo.write_text(f"""#!/bin/sh
case "$*" in *--no-run*) exit 0;; esac
echo "ran $*"
meet() {{
  touch "{tmp}/$1"
  for _ in $(seq 100); do [ -e "{tmp}/$2" ] && return; sleep 0.05; done
  echo "$1 ran without $2"
}}
case "$*" in
  *"--test spill"*) meet spill auto; sleep 0.2; touch "{tmp}/ended";;
  *"--test auto"*) meet auto spill;;
  *) [ -e "{tmp}/ended" ] || echo "ran beside spill";;
esac
case "$*" in *"--test {broken or "none"}"*) exit 101;; esac
""")
                cargo.chmod(0o755)
                env = dict(os.environ, GITHUB_JOB="host", RUNNER_TEMP=tmp, GITHUB_ENV=f"{tmp}/env",
                           GITHUB_STEP_SUMMARY=f"{tmp}/summary", PATH=f"{tmp}:{os.environ['PATH']}")
                result = subprocess.run(["bash", "-ec", f"{report}\n{step}"], env=env,
                                        capture_output=True, text=True)
                ran = [line for line in result.stdout.splitlines() if line.startswith("ran ")]
                self.assertEqual(sorted(suite for line in ran for suite in re.findall(r"--test (\w+)", line)),
                                 sorted(p.stem for p in (ci.ROOT / "crates/host/tests").glob("*.rs")
                                        if p.stem != "model_abi"))
                self.assertNotRegex(result.stdout, "ran without|ran beside")
                self.assertEqual(result.returncode != 0, bool(broken), result.stderr)
                errors = [line for line in result.stdout.splitlines() if line.startswith("::error::")]
                self.assertEqual(len(errors), 1 if broken else 0)
                self.assertTrue(all(f"--test {broken}" in line for line in errors), errors)

    def test_a_step_that_hides_a_failure_is_refused(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        ci.validate_workflow(workflow)
        for part, least in ((" --no-fail-fast", 9), ("          set +e\n", 3)):
            starts = [found.start() for found in re.finditer(re.escape(part), workflow)]
            self.assertGreaterEqual(len(starts), least)
            for at in starts:
                mutant = workflow[:at] + workflow[at + len(part):]
                with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                    ci.validate_workflow(mutant)
                self.assertIn("a failure must not hide", err.getvalue())



class LocalAudit(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        env = patch.dict(os.environ, GITHUB_ACTIONS="false", WARPSPEC_ALLOW_LARGE_PR_AUDIT="",
                         CARGO_TARGET_DIR=str(self.root), CARGO_BUILD_BUILD_DIR=str(self.root))
        env.start()
        self.addCleanup(env.stop)

    def test_concurrent_shards_keep_both_binaries_private(self) -> None:
        # Stand in for Cargo and libtest. Neither job may start testing until
        # both builds have written their CLI and identically named test binary.
        cargo = self.root / "cargo"
        cargo.write_text("""#!/usr/bin/env python3
import json, os, sys, time
from pathlib import Path

job = os.environ["JOB"]
root = Path(os.environ["SYNC"])
target = Path(os.environ["CARGO_TARGET_DIR"])
assert target == Path(os.environ["CARGO_BUILD_BUILD_DIR"])
cli = target / "warpspec"
test = target / "soundness_audit-test"
if Path(sys.argv[0]).name == "cargo":
    assert "--no-run" in sys.argv and not (root / job).exists()
    cli.write_text(job)
    test.write_text(Path(__file__).read_text() + "\\n# " + job)
    test.chmod(0o755)
    (root / job).write_text(str(target))
    for _ in range(500):
        if (root / "one").exists() and (root / "two").exists():
            break
        time.sleep(0.01)
    else:
        raise RuntimeError("builds did not overlap")
    print(json.dumps(dict(reason="compiler-artifact", executable=str(test),
                          target=dict(name="soundness_audit", kind=["test"]))))
else:
    assert cli.read_text() == job and Path(__file__).read_text().endswith("# " + job)
    if "--list" in sys.argv:
        if "--ignored" not in sys.argv:
            print("sample::one: test\\nsample::two: test")
    else:
        assert sys.argv[1:3] == ["--exact", "sample::" + job]
        print("test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out")
""")
        cargo.chmod(0o755)
        modules = self.root / "modules"
        modules.write_text("sample\n")
        env = dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ["PATH"],
                   SYNC=str(self.root))
        jobs = [subprocess.Popen(
            [sys.executable, ci.__file__, "affected-audit", str(modules), f"{i}/2"],
            env=dict(env, JOB=job), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        ) for i, job in enumerate(("one", "two"), 1)]
        for job in jobs:
            out, err = job.communicate(timeout=20)
            self.assertEqual(job.returncode, 0, err)
            self.assertIn("1 passed", out)
        self.assertNotEqual((self.root / "one").read_text(), (self.root / "two").read_text())

    def test_pre_push_rejects_large_selection_before_other_checks(self) -> None:
        tests = binary("soundness_audit", [f"sample::t{i}" for i in range(201)])
        with patch.object(ci, "cargo", return_value="sample\n"), \
                patch.object(ci, "head_commit", return_value="abc123"), \
                patch.object(ci, "listed", return_value=tests), patch.object(ci, "run_exact") as run, \
                patch.object(subprocess, "run") as checks, redirect_stderr(io.StringIO()) as log, \
                self.assertRaises(SystemExit):
            ci.main(["pre-push", "origin/master"])
        self.assertIn("[sample]: 201 tests, ~", log.getvalue())
        self.assertIn("audit-modules sample 1/2", log.getvalue())
        checks.assert_not_called()
        run.assert_not_called()
        with patch.object(ci, "listed", return_value=tests), patch.object(ci, "run_exact") as run, \
                redirect_stderr(io.StringIO()):
            for shard in ("1/2", "2/2"):
                ci.main(["audit-modules", "sample", shard])
            parts = [call.args[1] for call in run.call_args_list]
            self.assertEqual([len(part) for part in parts], [101, 100])
            self.assertCountEqual(parts[0] + parts[1], tests.names)

    def test_cap_boundary_outliers_and_overrides(self) -> None:
        names = [f"sample::t{i}" for i in range(200)]
        times = {names[0]: 600.0, "other::slow": 700.0, "sample::slow": 601.0}
        with patch.object(ci, "load_timings", return_value=times), \
                patch.object(ci, "listed", return_value=binary("soundness_audit", ["sample::slow"])), \
                patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()) as log:
            ci.preview_audit(names, False)
            with self.assertRaises(SystemExit):
                ci.main(["audit-modules", "sample"])
            self.assertIn("~601s", log.getvalue())
            self.assertIn("sample::slow", log.getvalue())
            run.assert_not_called()
            ci.main(["audit-modules", "sample", "--full"])
            with patch.dict(os.environ, WARPSPEC_ALLOW_LARGE_PR_AUDIT="1"):
                ci.main(["audit-modules", "sample"])
            with patch.dict(os.environ, GITHUB_ACTIONS="true"):
                ci.main(["audit-modules", "sample"])
            self.assertEqual(run.call_count, 3)

    def test_source_policy_precedes_even_selection(self) -> None:
        source = self.root / "tests/soundness_audit.rs"
        source.parent.mkdir()
        with patch.object(ci, "ROOT", self.root), patch.object(ci, "cargo") as cargo, \
                redirect_stderr(io.StringIO()):
            for attr in ["#[ignore]", '#[ignore = "slow"]', "#[cfg_attr(unix, ignore)]"]:
                source.write_text(attr)
                with self.assertRaises(SystemExit):
                    ci.main(["pre-push", "origin/master", "--full"])
            cargo.assert_not_called()

    def test_release_shard_locally_checks_its_own_tests_and_keeps_filters(self) -> None:
        names = ["sample::slow", "other::fast"]
        with patch.object(ci, "listed", return_value=binary("soundness_audit", names)), \
                patch.object(ci, "load_timings", return_value={names[0]: 650, names[1]: 1}), \
                patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()):
            args = ["run", "soundness_audit", "1/18"]
            with self.assertRaises(SystemExit):
                ci.main(args)
            with self.assertRaises(SystemExit):
                ci.main([*args, "--full", "--", "--skip", names[0]])
            run.assert_not_called()
            ci.main([*args, "--full"])
            ci.main(["run", "soundness_audit", "2/18"])
            self.assertEqual([call.args[1] for call in run.call_args_list], [[n] for n in names])

    def test_compiled_ignored_test_blocks_execution_even_with_override(self) -> None:
        artifact = json.dumps({"reason": "compiler-artifact", "executable": "test-binary",
                               "target": {"name": "soundness_audit", "kind": ["test"]}})
        with patch.object(ci, "cargo", return_value=artifact) as build, \
                patch.object(subprocess, "check_output", return_value="sample::t: test\n") as ls, \
                patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()) as log, \
                self.assertRaises(SystemExit):
            ci.main(["audit-modules", "sample", "--full"])
        build.assert_called_once()
        self.assertIn("--ignored", ls.call_args.args[0])
        self.assertIn("ignored soundness_audit tests: sample::t", log.getvalue())
        run.assert_not_called()

    def test_pre_push_reuses_listing_and_reports_only_success(self) -> None:
        tests = binary("soundness_audit", ["sample::a", "other::b"])
        with patch.object(ci, "cargo", return_value="sample\n"), \
                patch.object(ci, "listed", return_value=tests) as listed, \
                patch.object(subprocess, "run") as checks, patch.object(ci, "touched_crates") as units, \
                patch.object(ci, "head_commit", return_value="abc123"), \
                patch.object(ci, "run_exact") as run, redirect_stdout(io.StringIO()) as out, \
                redirect_stderr(io.StringIO()):
            ci.main(["pre-push", "origin/master"])
            listed.assert_called_once()
            checks.assert_called_once()
            units.assert_called_once_with("origin/master")
            run.assert_called_once_with(tests, ["sample::a"], ["--test-threads=2"])
            self.assertIn("Passed at abc123", out.getvalue())
            run.side_effect = SystemExit(1)
            with self.assertRaises(SystemExit):
                ci.main(["pre-push", "origin/master"])
            self.assertEqual(out.getvalue().count("Passed at"), 1)

    def test_no_modules_does_not_build_and_changed_head_cannot_pass(self) -> None:
        with patch.object(ci, "cargo", return_value=""), patch.object(ci, "listed") as listed, \
                patch.object(ci, "head_commit", side_effect=["before", "after"]), \
                patch.object(subprocess, "run"), patch.object(ci, "touched_crates"), \
                redirect_stdout(io.StringIO()) as out, \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            ci.main(["pre-push", "origin/master"])
        listed.assert_not_called()
        self.assertEqual(out.getvalue(), "")

    def test_touched_crates_tests_each_changed_package(self) -> None:
        workspace = ci.workspace_at(ci.ROOT)
        host = ("test", "--locked", "--manifest-path", "crates/host/Cargo.toml", "--features", "dynamic,lean", "--lib")
        members = ("test", "--locked", "-p", "warpspec-abi", "-p", "warpspec-modules", "--lib")
        program = ("test", "--locked", "-p", "warpspec", "--bins")
        tools = ("test", "--locked", "--manifest-path", "xtask/Cargo.toml", "--lib")
        for changed, commands in (
            ({"crates/modules/lib.rs", "crates/abi/src/lib.rs", "crates/abi/Cargo.toml"}, [members]),
            ({"crates/host/src/lib.rs"}, [host]),
            ({"src/main.rs"}, [program]),
            ({"xtask/src/lib.rs"}, [tools]),
            ({"crates/abi/x", "crates/modules/x", "crates/host/x", "src/x", "xtask/x"}, [host, members, program, tools]),
            ({"docs/cli.md", "tests/check.rs", "crates/removed/src/lib.rs"}, []),
        ):
            self.assertEqual(list(ci.unit_tests(workspace, changed)), commands, changed)

    def test_touched_crates_reuses_one_target_and_never_shares_it(self) -> None:
        targets = []

        def build(*args: str) -> str:
            target = Path(os.environ["CARGO_TARGET_DIR"])
            self.assertEqual(os.environ["CARGO_BUILD_BUILD_DIR"], str(target))
            targets.append((target, (target / "built").exists()))
            (target / "built").touch()
            return ""

        with patch.object(ci, "cargo", side_effect=build), \
                patch.object(ci, "snapshot", return_value=({"xtask/src/lib.rs"}, "")):
            ci.main(["touched-crates", "origin/master"])
            ci.main(["touched-crates", "origin/master"])
            with ci.private_target() as held:
                ci.main(["touched-crates", "origin/master"])
        (first, cold), (second, warm), (beside, apart) = targets
        self.assertEqual((first, second, cold, warm), (held, held, False, True))
        self.assertEqual((beside == held, apart, beside.exists()), (False, False, False))


class AuditReceipts(unittest.TestCase):
    def test_retry_requires_one_current_success_per_requested_shard(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            flat = root / "result"
            nested = root / "audit-result-2-0" / "result"
            nested.parent.mkdir()

            def summary(ids):
                with redirect_stdout(io.StringIO()) as output, redirect_stderr(io.StringIO()):
                    ci.audit_summary(root, "head", ids)
                return output.getvalue()

            for receipt in (flat, nested):
                for invalid in ("head 4/18", "head 4/18 cancelled", "base 4/18 success",
                                "head 4/18 failure", "head 3/18 success"):
                    receipt.write_text(invalid)
                    with self.subTest(receipt=receipt, invalid=invalid), self.assertRaises(SystemExit):
                        summary("4")
                receipt.write_text("head 4/18 success\n")
                self.assertIn("completed 1, failed 0, missing 17", summary("4"))
                with self.assertRaises(SystemExit):
                    summary("4,5")
                receipt.unlink()
            flat.write_text("head 4/18 success")
            nested.write_text("head 4/18 success")
            with self.assertRaises(SystemExit):
                summary("4")


class Preflight(unittest.TestCase):
    def test_duplicate_worker_is_rejected_before_emitting_the_matrix(self):
        with patch.object(ci, "CRATE_JOBS", {"xtask": ("warpspec-gen",)}), \
                redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()) as err, \
                self.assertRaises(SystemExit):
            ci.main(["matrix", "--include-soundness"])
        self.assertEqual(out.getvalue(), "")
        self.assertIn("duplicate job for xtask", err.getvalue())

    def test_workflow_requires_preflight_and_every_job(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        preflight = workflow.split("\n  preflight:\n")[1].split("\n  script-tests:\n")[0]
        scripts = workflow.split("\n  script-tests:\n")[1].split("\n  choose-runner:\n")[0]
        self.assertIn("run: python3 scripts/ci_tests.py validate\n", preflight)
        self.assertIn("run: python3 scripts/ci_tests.py script-tests\n", scripts)
        # every job waits for the first, and nothing but ci-required for the second
        self.assertNotIn("script-tests", preflight)
        self.assertEqual(re.findall(r"^    needs: .*\bscript-tests\b.*$", workflow, re.M),
                         re.findall(r"^    needs: \[preflight, script-tests, .*, action\]$", workflow, re.M))
        for job in (preflight, scripts):
            self.assertIn("runs-on: ubuntu-latest", job)
            self.assertNotIn("continue-on-error", job)
            self.assertNotIn("    if: ", job)
        with patch.object(ci, "cargo") as cargo:
            ci.main(["validate"])
            cargo.assert_not_called()
        for old, new in [
            ("needs: [preflight, choose-runner", "needs: [choose-runner"),
            ("needs: [preflight, script-tests, ", "needs: [preflight, "),
            ("needs: preflight", "needs: choose-runner"),
            ("macos, windows, action]", "macos, action]"),
            ("length == 16", "length == 15"),
            ('"preflight","script-tests",', '"preflight",'),
            ('"run_macos": "macos"', '"run_host": "macos"'),
            ("fail-fast: false", "fail-fast: true"),
            ("--test alias -- metal", "--test alias -- --skip slow"),
            ('all(.[]; .result == "success")', 'all(.[]; .result != "failure")'),
            ('all(.[]; .result == "success" or .result == "skipped")', 'all(.[]; .result != "cancelled")'),
            ("if: always()\n", "if: success()\n"),
            ('python3 scripts/ci_tests.py run "macos-$PART" $SHARD',
             'if [ "$GITHUB_EVENT_NAME" = pull_request ]; then exit 0; fi'),
        ]:
            with self.subTest(old=old), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                ci.validate_workflow(workflow.replace(old, new, 1))

    def test_the_gate_accepts_a_skipped_job_only_when_the_plan_left_it_out(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        required = workflow.split("\n  ci-required:\n")[1]
        script = textwrap.dedent(required.split("        run: |\n")[1])
        jobs = re.search(r"needs: \[(.+)\]", required)[1].split(", ")
        flags = {job: flag for flag, job in re.findall(r'"(run_\w+)": "([\w-]+)"', script)}
        self.assertEqual(len(flags), 8)

        def passes(asked, modules="[]", *, scope="focused", missing=None, **results):
            """Whether the gate passes when the plan asks for the jobs `asked`"""
            needs = {job: {"result": "skipped" if job in flags.keys() - asked else "success",
                           "outputs": {}} for job in jobs}
            needs["test-plan"]["outputs"] = {flag: "true" if job in asked else "false"
                                             for job, flag in flags.items() if flag != missing}
            needs["audit-plan"]["outputs"] = {} if modules is None else {"modules": modules}
            for job, result in results.items():
                needs[job.replace("_", "-")]["result"] = result
            with tempfile.NamedTemporaryFile() as summary:
                return subprocess.run(
                    ["bash", "-ec", script], capture_output=True,
                    env=dict(os.environ, RESULTS=json.dumps(needs), GITHUB_STEP_SUMMARY=summary.name,
                             ALLOW_FOCUSED_SKIP=str(scope == "focused").lower())).returncode == 0

        audit = {"build-linux", "soundness", "tests"}
        for name, accepted in [
            ("documentation alone", passes(set())),
            ("every job asked for ran", passes(audit, '["x"]')),
        ]:
            self.assertTrue(accepted, name)
        for name, accepted in [
            ("audit modules chosen, soundness skipped", passes(set(), '["lazy_union"]')),
            ("no list of modules", passes(set(), None)),
            ("the build skipped, and its tests with it",
             passes({"build-linux", "tests-prebuilt"}, build_linux="skipped", tests_prebuilt="skipped")),
            ("a flag the plan did not give", passes(set(), missing="run_soundness")),
            ("a job asked for failed", passes({"host"}, host="failure")),
            ("a job asked for was cancelled", passes({"host"}, host="cancelled")),
        ]:
            self.assertFalse(accepted, name)
        every = set(flags)
        self.assertTrue(passes(every, scope="full"))
        for job in jobs:
            self.assertFalse(passes(every, **{job: "skipped"}), job)
            self.assertFalse(passes(every, **{job: "skipped"}, scope="full"), job)

    def test_a_full_batch_asks_for_every_job(self):
        plan = ci.pr_plan({"README.md"}, full_batch=True)
        asked = {key: value for key, value in plan.items() if key.startswith("run_")}
        self.assertEqual(asked, dict.fromkeys(asked, True))
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        for flag in asked:
            self.assertIn(f"      {flag}: ${{{{ steps.plan.outputs.{flag} }}}}\n", workflow)
        self.assertEqual(len(asked), 8)

    def test_pr_plan_focuses_routine_prs_and_keeps_full_batch_complete(self):
        full = ci.pr_plan({"docs/readme.md"}, full_batch=True)
        self.assertTrue(full["run_tests"])
        self.assertTrue(full["run_host"])
        self.assertTrue(full["run_macos"])
        self.assertTrue(full["run_windows"])
        self.assertTrue(full["run_action"])
        self.assertEqual(full["macos_matrix"], ci.platform_jobs("macos"))
        self.assertEqual(full["windows_matrix"], ci.platform_jobs("windows"))

        docs = ci.pr_plan({"README.md", "docs/cli.md"})
        self.assertFalse(docs["run_tests"])
        self.assertFalse(docs["run_host"])
        self.assertFalse(docs["run_macos"])
        self.assertFalse(docs["run_windows"])
        self.assertFalse(docs["run_action"])
        # nothing would use the product, so nothing builds it
        for path in ("README.md", "scripts/ci_timings.py", "justfile"):
            plan = ci.pr_plan({path})
            self.assertFalse(plan["run_build_linux"] or plan["run_soundness"], path)
        for path in ("tests/alias.rs", "crates/tableau/src/lib.rs", "src/main.rs",
                     "results/release-inventory.json", "xtask/src/cli.rs"):
            plan = ci.pr_plan({"README.md", path})
            self.assertTrue(plan["run_build_linux"] and plan["run_soundness"], path)
        self.assertTrue(full["run_build_linux"] and full["run_soundness"])

        xtask_only = ci.pr_plan({"xtask/src/verify/kept_tests.rs"})
        self.assertEqual([j["part"] for j in xtask_only["matrix"]["include"]], ["xtask"])
        self.assertFalse(xtask_only["run_host"])
        self.assertFalse(xtask_only["run_macos"])
        self.assertFalse(xtask_only["run_windows"])

        gen_only = ci.pr_plan({"crates/gen/src/pipeline/analysis.rs"})
        self.assertEqual([j["name"] for j in gen_only["matrix"]["include"]],
                         ["crates-gen", "crates-lir", "crates", f"cli 1/{ci.CLI_SHARDS}",
                          f"check 1/{ci.SHARDED['check']}", f"tlc 1/{ci.SHARDED['tlc']}"])
        self.assertFalse(gen_only["run_host"])
        self.assertFalse(gen_only["run_macos"])
        self.assertFalse(gen_only["run_windows"])

        for parity_path in ("crates/gen/src/pipeline/emit.rs", "crates/lir/src/rust_emit.rs"):
            plan = ci.pr_plan({parity_path})
            self.assertIn("crates-gen", [j["part"] for j in plan["matrix"]["include"]], parity_path)

        full_plan = ci.pr_plan(set(), full_batch=True)
        direct_names = [j["name"] for j in full_plan["direct_matrix"]["include"]]
        prebuilt_names = [j["name"] for j in full_plan["prebuilt_matrix"]["include"]]
        all_names = [j["name"] for j in full_plan["matrix"]["include"]]
        self.assertEqual(sorted(direct_names + prebuilt_names), sorted(all_names))
        self.assertFalse(set(direct_names) & set(prebuilt_names))
        self.assertIn("xtask", prebuilt_names)
        self.assertIn("crates-gen", direct_names)

        check_edit = ci.pr_plan({"tests/check.rs", "tests/widen.rs"})
        parts = [j["part"] for j in check_edit["matrix"]["include"]]
        self.assertEqual(parts, ["cli", *["check"] * ci.SHARDED["check"]])
        # neither platform's core job runs these suites, and a Mac builds the Metal tests of the first
        self.assertEqual(check_edit["macos_matrix"], [ci.METAL_JOB])
        self.assertFalse(check_edit["run_windows"])

    def test_a_change_to_a_test_the_metal_job_builds_selects_it(self):
        def planned(path):
            return ci.METAL_JOB in ci.pr_plan({path})["macos_matrix"]

        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        commands = re.findall(r"^ +(cargo test .* --no-run .*)$", workflow.split("\n  macos:\n")[1], re.M)
        built = {suite for command in commands for suite in re.findall(r"--test (\w+)", command)}
        self.assertLessEqual({"metal_matrix", "metal_package"}, built)
        for suite in sorted(path.stem for path in (ci.ROOT / "tests").glob("*.rs")):
            self.assertEqual(planned(f"tests/{suite}.rs"), suite in built, suite)
        for path, selected in [("crates/metal/src/runtime.rs", True), ("crates/metal/tests/golden.rs", True),
                               # metal_package compiles the first, and no Metal test the second
                               ("src/device.rs", True), ("src/report.rs", False),
                               ("crates/gen/src/pipeline/analysis.rs", False)]:
            self.assertEqual(planned(path), selected, path)

        # the plan follows the job, with no list of its own
        workspace = ci.workspace_at(ci.ROOT)
        claim = workspace.claim("tests/metal_package.rs")
        for old, new in [(" --test metal_package", ""), (" --no-run -p warpspec ", " -p warpspec ")]:
            self.assertIn(old, commands[1])
            job = "\n".join(f"          {command}" for command in (commands[0], commands[1].replace(old, new)))
            left = workspace.built_by(job)
            self.assertIn(ci.Target(ci.METAL, "golden"), left)
            with patch.object(ci, "metal_build", return_value=left):
                self.assertEqual(ci.focused_plan(workspace, claim)["macos_matrix"], [])

    def test_validate_test_coverage_rejects_unrun_host_suite(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        ci.validate_test_coverage(ci.ROOT, workflow)
        for suite, ran in (("spill", "--test spill >"), ("model_abi", "dynamic,lean,sweep --test model_abi")):
            # clippy and the build still name the suite
            self.assertEqual(workflow.count(ran), 1)
            broken = workflow.replace(ran, ran.replace(f"--test {suite}", ""))
            with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                ci.validate_test_coverage(ci.ROOT, broken)
            self.assertIn(suite, err.getvalue())

    def test_audit_skip_policy_includes_nested_modules_and_conditional_attributes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "soundness_audit.rs").touch()
            (root / "tlc.rs").touch()
            nested = root / "soundness_audit" / "nested" / "case.rs"
            nested.parent.mkdir(parents=True)
            nested.write_text("#[cfg_attr(unix, allow(dead_code))]")
            ci.validate_audit(root)
            for attr in ["#[ignore]", '#[ignore = "slow"]', "#[cfg_attr(unix, ignore)]",
                         '# [ cfg_attr( all(unix, test),\n ignore = "slow" ) ]']:
                nested.write_text(attr)
                with self.subTest(attr=attr), redirect_stderr(io.StringIO()) as err, \
                        self.assertRaises(SystemExit):
                    ci.validate_audit(root)
                self.assertIn("case.rs", err.getvalue())


def package_names():
    """Each package's directory and name, read without the planner's model"""
    manifests = [*ci.ROOT.glob("crates/*/Cargo.toml"), ci.ROOT / "xtask/Cargo.toml",
                 ci.ROOT / "xtask/fetch-corpus/Cargo.toml"]
    return {f"{m.parent.relative_to(ci.ROOT).as_posix()}/": tomllib.loads(m.read_text())
            ["package"]["name"] for m in manifests}


def executed(job, broken=lambda target: False):
    """The (package, suite) pairs the commands of a Linux job test, with None for unit tests

    A command that tests a `broken` pair fails as cargo or libtest would.
    """
    homes = package_names()
    suites = {name: sorted(p.stem for p in (ci.ROOT / home / "tests").glob("*.rs"))
              for home, name in [*homes.items(), ("", "warpspec")]}
    ran = set()

    def cargo(command, *args, **_):
        if command != "test":
            return ""
        args = args[:args.index("--")] if "--" in args else args
        given = {flag: [args[i + 1] for i, arg in enumerate(args) if arg == flag]
                 for flag in ("-p", "--exclude", "--test", "--manifest-path")}
        packages = given["-p"]
        if "--workspace" in args:
            packages = {name for home, name in homes.items()
                        if home.startswith("crates/") and name != "warpspec-host"} | {"warpspec"}
            packages -= set(given["--exclude"])
        elif given["--manifest-path"] == ["xtask/Cargo.toml"]:
            packages = ["xtask"]
        tested = set()
        for package in packages:
            narrowed = given["--test"] or "--bins" in args
            tested.update((package, s) for s in (given["--test"] if narrowed else suites[package]))
            if not narrowed or "--bins" in args:
                tested.add((package, None))
        ran.update(tested)
        if any([broken(target) for target in tested]):
            raise subprocess.CalledProcessError(101, "cargo test")
        return ""

    def listed(suite):
        ran.add(("warpspec", suite))
        return binary(suite, [*(f"case_{i}" for i in range(100)), "case_on_rustc"])

    def libtest(tests, names, extra):
        if broken(("warpspec", tests.suite)):
            sys.exit(101)

    def targets(package, manifest="Cargo.toml"):
        return suites[package]

    with patch.object(ci, "cargo", side_effect=cargo), patch.object(ci, "listed", listed), \
            patch.object(ci, "test_targets", targets), patch.object(ci, "run_exact", libtest), \
            patch.dict(os.environ), redirect_stderr(io.StringIO()):
        ci.run(job["part"], job["shard"] or None, [], False)
    return ran


def failing(jobs, *broken, variables=None):
    """The names of `jobs` that fail when the `broken` pairs do"""
    failed = []
    for job in jobs:
        with patch.dict(os.environ, variables or {}):
            try:
                executed(job, lambda target: target in broken)
            except (subprocess.CalledProcessError, SystemExit):
                failed.append(job["name"])
    return failed


def workflow_env(name):
    """The variables a workflow sets for all its jobs"""
    block = re.search(r"^env:\n((?:  .*\n)+)", (ci.ROOT / ".github/workflows" / name).read_text(), re.M)
    return dict(re.findall(r'^  (WARPSPEC_\w+): "?([^"\n]+)"?$', block[1], re.M))


class Impact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workspace = ci.workspace_at(ci.ROOT)
        cls.ran = {job["name"]: executed(job) for job in ci.linux_matrix()}
        cls.plans = {}

    def planned(self, path):
        """The targets the Linux jobs selected for `path` run, and the whole plan"""
        claim = self.workspace.claim(path)
        if not isinstance(claim, ci_impact.Claim):
            plan = ci.pr_plan(set(), full_batch=True)
        else:
            if claim not in self.plans:
                self.plans[claim] = ci.focused_plan(self.workspace, claim)
            plan = self.plans[claim]
        return set().union(*(self.ran[j["name"]] for j in plan["matrix"]["include"])), plan

    def test_the_model_of_each_linux_job_is_what_it_runs(self):
        for job in ci.linux_matrix():
            modeled = {(t.package, t.suite)
                       for t in ci.part_targets(self.workspace, job["part"], job["shard"])}
            # every job builds the tool that fetches the corpus; xtask's stands for them
            modeled = {t for t in modeled if t[0] != "fetch-corpus"}
            self.assertEqual(modeled, self.ran[job["name"]], job["name"])

    def test_every_tracked_file_selects_a_job_that_can_fail_or_has_a_reason(self):
        homes = sorted(package_names().items(), key=lambda item: -len(item[0]))
        elsewhere = {(t.package, t.suite) for t in ci.unplanned_targets()}
        untested = {}
        full = []
        files = sorted(ci.git_paths("ls-files", "-z"))
        self.assertGreater(len(files), 5000)
        for path in files:
            claim = self.workspace.claim(path)
            if isinstance(claim, ci_impact.Untested):
                untested.setdefault(claim.reason, []).append(path)
                continue
            if isinstance(claim, ci_impact.Everything):
                full.append(path)
                continue
            ran, plan = self.planned(path)
            package = next((name for home, name in homes if path.startswith(home)), None)
            if path.endswith(".md"):
                self.assertTrue(ran, path)
            elif package == "warpspec-host":
                self.assertTrue(plan["run_host"], path)
            elif package == "fetch-corpus":
                self.assertTrue(plan["run_tests_prebuilt"], path)
            elif package:
                home = next(home for home, _ in homes if path.startswith(home))
                inner = Path(path.removeprefix(home)).parts
                suite = inner[1].removesuffix(".rs") if inner[0] == "tests" else None
                if (package, suite) not in elsewhere:
                    self.assertIn(package, {owner for owner, _ in ran}, path)
            elif path.startswith("src/") or path == "build.rs":
                self.assertIn(("warpspec", None), ran, path)
            elif path.startswith("tests/"):
                suite = Path(path).parts[1].removesuffix(".rs")
                if (ci.ROOT / f"tests/{suite}.rs").is_file():
                    self.assertIn(("warpspec", suite), ran | elsewhere, path)
                else:
                    self.assertTrue(ran, path)
            else:
                self.assertTrue(ran or plan["run_host"] or plan["run_action"], path)
        for path in (p for paths in untested.values() for p in paths):
            self.assertFalse(path.endswith((".rs", "Cargo.toml", "Cargo.lock")), path)
        self.assertLessEqual(len(untested), 16, sorted(untested))
        self.assertLess(len(full), 30, full)

    def test_soundness_runs_whenever_select_audit_can_pick_a_module(self):
        source = (ci.ROOT / ci_impact.AUDIT_RULES).read_text()
        table = source[source.index("const RULES: "):]
        table = table[:table.index("\n];")]
        modules = {path.stem for path in (ci.ROOT / "tests/soundness_audit").glob("*.rs")}
        # every string of the table that is not the name of a module is a path
        paths = {text for text in re.findall(r'"([^"]+)"', table) if text not in modules}
        self.assertEqual(paths, set(self.workspace.audit_rules))
        self.assertGreater(len(paths), 150)
        skipped = [path for path in sorted(ci.git_paths("ls-files", "-z"))
                   if isinstance(self.workspace.claim(path), ci_impact.Untested)
                   and not ci.needs_soundness(self.workspace, {path},
                                              ci.Claim(frozenset(), frozenset()))]
        self.assertFalse([p for p in skipped if p.startswith(tuple(paths)) and not p.endswith(".md")])
        # the job also compares the names of these suites with the release inventory
        self.assertFalse([p for p in skipped if p.endswith(".rs") or "release-inventory" in p])
        self.assertIn("README.md", skipped)

    def test_runtime_crates_select_the_jobs_that_build_them(self):
        for crate in ("store", "tableau", "gpu", "cuda"):
            _, plan = self.planned(f"crates/{crate}/src/lib.rs")
            names = [job["name"] for job in plan["matrix"]["include"]]
            self.assertIn("crates", names, crate)
            self.assertIn(f"cli 1/{ci.CLI_SHARDS}", names, crate)
        # the host builds against these two and not the others
        self.assertEqual([self.planned(f"crates/{crate}/src/lib.rs")[1]["run_host"]
                          for crate in ("store", "tableau", "gpu", "cuda")],
                         [True, True, False, False])

    def test_a_changed_suite_runs_in_the_shard_that_holds_it(self):
        for path in sorted((ci.ROOT / "tests").glob("*.rs")):
            suite = path.stem
            if suite in ci.GPU_ONLY_SUITES:
                continue
            ran, plan = self.planned(f"tests/{suite}.rs")
            if suite == "soundness_audit":
                # audit-plan reads the same diff and the soundness job always runs
                self.assertEqual(plan["matrix"]["include"], [])
                continue
            self.assertIn(("warpspec", suite), ran)
            self.assertLessEqual(len(plan["matrix"]["include"]),
                                 ci.ALL_SHARDED.get(suite, 1), suite)

    def test_an_unclaimed_path_runs_everything(self):
        with redirect_stderr(io.StringIO()) as err:
            plan = ci.pr_plan({"docs/cli.md", "new-tool/main.go"})
            full = ci.pr_plan(set(), full_batch=True)
        self.assertEqual(plan, full)
        self.assertIn("nothing claims new-tool/main.go", err.getvalue())

    def test_a_reader_outside_the_package_is_selected(self):
        for path, reader in [
            ("crates/metal/msl/prelude.metal", ("warpspec-lir", "trap_parity")),
            ("specs/regress/LiveIdle.tla", ("warpspec-gen", "steps_regress")),
            ("model/gen/live_idle.rs", ("warpspec-cranelift", "live")),
            ("results/tlc-suite/baseline.tsv", ("xtask", None)),
            ("crates/lir/tests/support/trap_cases.rs", ("warpspec-cranelift", "trap_parity")),
        ]:
            self.assertIn(reader, self.planned(path)[0], path)

    def test_features_bound_what_the_host_builds(self):
        dependents = self.workspace.dependents
        self.assertIn("warpspec-host", dependents["warpspec-tableau"])
        # the host takes the tableau without its front end, so sema never reaches it
        self.assertNotIn("warpspec-host", dependents["warpspec-sema"])
        self.assertIn("warpspec", dependents["warpspec-sema"])

    def test_the_quick_gate_tests_every_changed_crate_at_once(self):
        crates = sorted(p.parent.parent.name for p in ci.ROOT.glob("crates/*/src/lib.rs"))
        self.assertGreater(len(crates), 6)
        names = package_names()
        with redirect_stderr(io.StringIO()):
            checks = list(ci.quick_checks(
                self.workspace, {f"crates/{crate}/src/lib.rs" for crate in crates}))
        command = next(check.command for check in checks if check.name == "crate-libs")
        tested = {command[i + 1] for i, arg in enumerate(command) if arg == "-p"}
        self.assertEqual(tested, {names[f"crates/{crate}/"] for crate in crates}
                         - {"warpspec-host"})
        self.assertLessEqual({"warpspec-cuda", "warpspec-metal"}, tested)

    def test_the_contract_suites_share_one_build(self):
        """Apart, the packages' features differ, and cargo compiles the crates they share twice"""
        [everything] = ci.ratchet_checks(None)
        self.assertEqual(everything.command[-10:], (
            "-p", "warpspec-gen", "-p", "warpspec-interp", "--test", "gpu_eligibility_ratchet",
            "--test", "refusal_neighbors", "--test", "metamorphic_laws"))
        # one failed suite must not hide the others
        self.assertIn("--no-fail-fast", everything.command)
        for package, suites in ci.RATCHETS.items():
            [alone] = ci.ratchet_checks(ci_impact.Claim(frozenset(), frozenset({package})))
            self.assertEqual([arg for arg in alone.command if arg in {*ci.RATCHETS, *sum(ci.RATCHETS.values(), ())}],
                             [package, *suites])
            for suite in suites:
                self.assertTrue((ci.ROOT / f"crates/{package.removeprefix('warpspec-')}/tests/{suite}.rs").is_file())
        self.assertEqual([*ci.ratchet_checks(ci_impact.Claim(frozenset(), frozenset()))], [])


class RustcComparison(unittest.TestCase):
    """The suites that can compare with the rustc backend do so nightly and before a release"""

    def setUp(self):
        self.workspace = ci.workspace_at(ci.ROOT)
        self.workflows = {p.name: p.read_text()
                          for p in (ci.ROOT / ".github/workflows").glob("*.yml")}

    def rejected(self, message, workspace=None, **changed):
        workflows = self.workflows | {f"{k.replace('_', '-')}.yml": v for k, v in changed.items()}
        with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            ci.validate_rustc(workspace or self.workspace, workflows)
        self.assertIn(message, err.getvalue())

    def test_suites_that_reach_the_variable_through_shared_code_are_found(self):
        readers = {t.suite for t in self.workspace.gated_by(ci.TEST_RUSTC)}
        self.assertLessEqual({"alias", "check", "conform", "soundness_audit", "tlc", "widen"},
                             readers)
        self.assertNotIn("sany", readers)

    def gated_with(self, source, path="xtask/src/lib.rs"):
        """The readers among xtask and the shared test code once the file at `path` holds `source`"""
        mutant = ci_impact.Workspace(ci.ROOT)
        mutant.text = {name: text for name, text in self.workspace.text.items()
                       if name.startswith("tests/support/")} | {path: source}
        return mutant.gated_by(ci.TEST_RUSTC)

    def test_code_that_reads_the_variable_is_a_reader(self):
        constant = f'const ENGINES: &str = "{ci.TEST_RUSTC}";\n'
        for source in (f'fn on() -> bool {{ std::env::var("{ci.TEST_RUSTC}").is_ok() }}\n',
                       f'fn on() -> bool {{ env::var_os(\n    "{ci.TEST_RUSTC}",\n).is_some() }}\n',
                       f'const ON: Option<&str> = option_env!("{ci.TEST_RUSTC}");\n',
                       constant + "fn on() -> bool { env::var(Self::ENGINES).is_ok() }\n",
                       "fn on() -> bool { harness::test_rustc_enabled() }\n"):
            self.assertIn(ci.Target("xtask", None), self.gated_with(source), source)

    def test_code_that_sets_the_variable_for_a_command_is_not(self):
        constant = f'const ENGINES: &str = "{ci.TEST_RUSTC}";\n'
        for source in (f'fn run(cmd: &mut Command) {{ cmd.env("{ci.TEST_RUSTC}", "1"); }}\n',
                       constant + 'fn run(cmd: &mut Command) { cmd.env(Self::ENGINES, "1"); }\n',
                       f'fn on() {{ unsafe {{ env::set_var("{ci.TEST_RUSTC}", "1") }} }}\n',
                       f'const SCRIPT: &str = "[ \\"${ci.TEST_RUSTC}\\" = 1 ] || exit 1";\n',
                       f"/// Sets `{ci.TEST_RUSTC}=1`\nfn run() {{}}\n",
                       "/// Goes through `harness::test_rustc_enabled`\nfn run() {}\n",
                       'const CALL: &str = r#"harness::test_rustc_enabled() "#;\n'):
            self.assertEqual(self.gated_with(source), frozenset(), source)

    def test_only_the_named_function_passes_the_variable_on(self):
        for path, function in ci_impact.PASSES_ON:
            read = f'() -> bool {{ env::var("{ci.TEST_RUSTC}").is_ok() }}\n'
            self.assertIn(f"fn {function}(", self.workspace.text[path])
            self.assertEqual(self.gated_with(f"fn {function}{read}", path), frozenset())
            for source, where in ((f"fn {function}{read}fn other{read}", path),
                                  (f"fn other{read}", path),
                                  (f"fn {function}{read}", "xtask/src/lib.rs")):
                self.assertIn(ci.Target("xtask", None), self.gated_with(source, where), source)

    def test_the_cells_of_one_backend_run_where_they_compare_something(self):
        source = (ci.ROOT / "tests/cross_product.rs").read_text()
        cells = re.findall(r"^    (\w+): &\w+, [\w\"]+;$", source, re.M)
        rustc = [name for name in cells if name.endswith(ci.ONLY_RUSTC)]
        self.assertEqual((len(cells), len(rustc)), (12, 4))
        self.assertEqual(ci.shard_names("rustc-cross_product", cells), rustc)
        # `--skip` takes any part of a name
        self.assertEqual({path for path, text in self.workspace.text.items()
                          if path.startswith("tests/") and re.search(rf"fn \w*{ci.ONLY_RUSTC}\w", text)}, set())
        for part in ("check", "tlc", "soundness_audit"):
            self.assertEqual(ci.shard_names(part, cells), [n for n in cells if n not in rustc])

    def test_no_job_passes_a_test_that_would_check_nothing(self):
        target = ci.Target("warpspec", "planted")
        command = ci.PlatformCommand(("warpspec",), ("--test", "planted"))
        named = [ci_slice.Tests(target, ("one_on_jit", "one_on_rustc"), "an edit"),
                 ci_slice.Tests(target, ("one_on_rustc",), "an edit")]

        def arguments(variable, source):
            """What each way to run a suite passes to libtest"""
            attempt, given = Mock(return_value=True), []
            with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)), \
                    patch.dict(os.environ, {ci.TEST_RUSTC: variable}), \
                    patch.object(ci, "prebuilt", return_value=None), patch.object(ci, "keep_cache"), \
                    patch.object(ci, "needs_gpu", return_value=False), \
                    patch.object(ci, "workspace_at", return_value=self.workspace), \
                    patch.object(ci, "platform_commands", return_value=[command]), \
                    patch.object(ci, "every_command", return_value=contextlib.nullcontext(attempt)), \
                    redirect_stderr(io.StringIO()):
                (Path(tmp) / "tests/planted").mkdir(parents=True)
                (Path(tmp) / "tests/planted/cells.rs").write_text(source)
                ci.run_suites(attempt, ["alias", "planted"], [])
                given.append(attempt.call_args.args)
                ci.run_platform("windows", "core", None)
                given.append(attempt.call_args.args)
                given += [check.command for part in named
                          for check in ci.slice_checks(set(), ci_slice.Slice((part,)))]
            return [args[args.index("--") + 1:] if "--" in args else () for args in given]

        names = ["alias::cases_on_rustc::one", "alias::one", "alias::one_on_rustc"]
        for variable, selected in (("", names[1:2]), ("1", names)):
            with patch.dict(os.environ, {ci.TEST_RUSTC: variable}):
                self.assertEqual(ci.select_audit(names, {"alias"}, None), selected)

        gated = "#[test]\nfn one_on_rustc() {}\n"
        self.assertEqual(arguments("", "backend_tests!(cases_on_rustc, \"rustc\");\n")[:2],
                         [("--skip", "_on_rustc")] * 2)
        left_out = ("--skip", "_on_rustc")
        self.assertEqual(arguments("", gated),
                         [left_out, left_out, ("--exact", "one_on_jit"), left_out])
        self.assertEqual(arguments("1", gated),
                         [(), (), ("--exact", "one_on_jit", "one_on_rustc"), ("--exact", "one_on_rustc")])
        self.assertEqual(arguments("", "#[test]\nfn one_on_jit() {}\n")[:2], [(), ()])

    def test_every_reader_has_a_job_that_turns_the_comparison_on(self):
        ci.validate_rustc(self.workspace, self.workflows)
        for job in ci.linux_matrix(soundness_only=True):
            if job["part"] == "soundness_audit":
                continue
            compared = set()
            ran = executed(job, lambda t: os.environ.get(ci.TEST_RUSTC) == "1" and compared.add(t))
            self.assertEqual(ran, compared)
            self.assertEqual(
                ran, {(t.package, t.suite)
                      for t in ci.part_targets(self.workspace, job["part"], job["shard"])})

    def test_the_audit_runs_binaries_of_the_planned_commit_or_fails(self):
        audit = self.workflows["soundness-audit.yml"]
        blocks = re.split(r"^  ([\w-]+):$", audit.split("\njobs:\n")[1], flags=re.M)
        jobs = dict(zip(blocks[1::2], blocks[2::2]))
        self.assertIn('\n  WARPSPEC_CARGO_PROFILE: ci-test\n', audit)
        # the plan refuses a commit whose ci_tests.py lacks this text
        marker = re.search(r"grep -q '([^']+)' scripts/ci_tests\.py", jobs["plan"])[1]
        self.assertIn(marker, (ci.ROOT / "scripts/ci_tests.py").read_text())
        for job in ("build", "shards"):
            self.assertIn("ref: ${{ needs.plan.outputs.sha }}", jobs[job])
        self.assertIn("needs: [plan, build]", jobs["shards"])
        self.assertIn("WARPSPEC_PREBUILT_MANIFEST=", jobs["shards"])
        lines = jobs["inventory"].split("SHARDS: ${{ inputs.shards }}\n")[1]
        step = lines[lines.index("          # a retry"):]
        needed = dict.fromkeys(jobs.keys() - {"inventory"}, "success")
        for shards, changed, passes in [
            ("", {}, True), ("2,5", {"platform-rustc": "skipped"}, True), ("", {"platform-rustc": "skipped"}, False),
            *(("", {job: "failure"}, False) for job in needed),
            *(("2,5", {"platform-rustc": "skipped", job: "failure"}, False) for job in needed),
        ]:
            results = needed | changed
            script = re.sub(r"\$\{\{ needs\.([\w-]+)\.result \}\}", lambda job: results[job[1]], step)
            done = subprocess.run(["bash", "-eo", "pipefail", "-c", script], env={**os.environ, "SHARDS": shards})
            self.assertEqual(done.returncode == 0, passes, (shards, changed))
        self.assertIn("needs: [plan, build, shards, platform-rustc]", jobs["inventory"])

    def test_a_retry_of_chosen_audit_shards_leaves_the_comparison_out(self):
        self.assertEqual([j["name"] for j in ci.linux_matrix(soundness_only=True, ids="2,5")],
                         ["soundness_audit 2/18", "soundness_audit 5/18"])

    def test_a_missing_job_is_refused(self):
        jobs = ci.linux_matrix(soundness_only=True)
        self.assertEqual(len(jobs), 28)
        for missing in jobs:
            with self.subTest(missing["name"]), \
                    patch.object(ci, "linux_matrix", return_value=[j for j in jobs if j != missing]):
                self.rejected(f"lacks the jobs {missing['name']}")

    def test_a_reader_without_a_job_is_refused(self):
        gated = self.workspace.gated_by(ci.TEST_RUSTC)
        with patch.object(ci, "rustc_cli_shards", return_value=[["alias"]] * 4):
            self.rejected("compares with the rustc backend in")
        plan = ci.rustc_cli_shards(self.workspace)
        for lost in sum(plan, []):
            with self.subTest(lost), patch.object(
                    ci, "rustc_cli_shards", return_value=[[s for s in shard if s != lost] for shard in plan]):
                name = ci.command_target(lost).suite or "unit tests"
                self.rejected(f"compares with the rustc backend in warpspec/{name}\n")
        with patch.object(ci_impact.Workspace, "gated_by",
                          return_value=gated | {ci.Target("warpspec-gen", "new_suite")}):
            self.rejected("warpspec-gen/new_suite")

    def test_each_system_compares_the_suites_it_compared_before(self):
        moved = ("alias", "conform", "io_replay", "parallel_cdot_count_parity", "pipeline_cli", "progress",
                 "small_shapes_cli", "symmetry")
        for system, suites, skips in (("macos", (*moved, "tlc"), ["real_rustc", "metal"]),
                                      ("windows", moved, ["real_rustc"])):
            ran = []
            with patch.dict(os.environ, {ci.TEST_RUSTC: "", "WARPSPEC_CARGO_PROFILE": ""}), \
                    patch.object(ci, "cargo", lambda *args, **_: ran.append((os.environ[ci.TEST_RUSTC], args))):
                ci.main(["run", f"{system}-rustc"])
            self.assertEqual([on for on, _ in ran], ["1", "1"])
            build, tests = (args for _, args in ran)
            self.assertEqual(build, (*tests[:tests.index("--")], "--no-run"))
            self.assertEqual(re.findall(r"--test (\S+)", " ".join(tests)), sorted(suites))
            self.assertIn("--bins", build)
            self.assertEqual(re.findall(r"--skip (\S+)", " ".join(tests)), skips)

    def test_a_shard_runs_the_unit_tests_with_the_comparison(self):
        plan = ci.rustc_cli_shards(self.workspace)
        [k] = [k for k, suites in enumerate(plan, 1) if ci.UNIT_TESTS in suites]
        ran = []
        with patch.dict(os.environ, {ci.TEST_RUSTC: "", "WARPSPEC_CARGO_PROFILE": ""}), \
                patch.object(ci, "cargo", lambda *args, **_: ran.append((os.environ[ci.TEST_RUSTC], args))):
            ci.main(["run", "rustc-cli", f"{k}/{len(plan)}"])
        self.assertEqual([on for on, args in ran if "--bins" in args], ["1"])

    def test_a_system_without_the_comparison_is_refused(self):
        audit, nightly = self.workflows["soundness-audit.yml"], self.workflows["nightly-soundness.yml"]
        for system in ("macos", "windows"):
            row = re.search(rf"^ +- {{part: {system}-rustc,.*\n", audit, re.M)[0]
            self.rejected(f"{system}: no job there compares with the rustc backend in warpspec/alias, ",
                          soundness_audit=audit.replace(row, ""))
        self.rejected("macos: no job", soundness_audit=audit.replace('run "$PART"\n', 'plan "$PART"\n'))
        for lost in (f'{ci.TEST_RUSTC}: "1"', " --test tlc"):
            self.assertEqual(nightly.count(lost), 1)
            self.rejected("windows: no job there compares with the rustc backend in warpspec/tlc",
                          nightly_soundness=nightly.replace(lost, ""))

    def test_a_suite_new_to_a_system_needs_a_comparison_or_a_reason(self):
        with patch.object(ci, "PLATFORM_CLI", (*ci.PLATFORM_CLI, "widen")):
            self.rejected("macos: no job there compares with the rustc backend in warpspec/widen")
        [row] = ci.LINUX_ONLY_RUSTC
        for change, message in (
            ({"suites": row.suites[1:]}, "no job there compares with the rustc backend in warpspec/dfid"),
            ({"systems": ("macos",)}, "windows: no job there"),
            ({"suites": (*row.suites, "alias")}, "excuses without need warpspec/alias"),
            ({"suites": (*row.suites, "cache_doctor")}, "excuses without need warpspec/cache_doctor"),
        ):
            with patch.object(ci, "LINUX_ONLY_RUSTC", (replace(row, **change),)):
                self.rejected(message)
        with patch.object(ci, "PLATFORM_RUSTC", {**ci.PLATFORM_RUSTC, "macos": (*ci.PLATFORM_RUSTC["macos"], "cache_doctor")}):
            self.rejected("in suites that cannot: warpspec/cache_doctor")

    def test_the_workflow_must_set_the_variable_and_be_called(self):
        audit = self.workflows["soundness-audit.yml"]
        self.rejected("must set", soundness_audit=audit.replace(f'  {ci.TEST_RUSTC}: "1"\n', ""))
        self.rejected("must run", soundness_audit=audit.replace("--soundness-only", ""))
        call = "uses: ./.github/workflows/soundness-audit.yml"
        self.rejected("release.yml must call",
                      release=self.workflows["release.yml"].replace(call, ""))
        self.rejected("no scheduled workflow",
                      nightly_soundness=self.workflows["nightly-soundness.yml"].replace(call, ""))


class PlatformSuites(unittest.TestCase):
    """A suite keeps its macOS and Windows jobs when it moves to another package"""

    def setUp(self):
        self.workspace = ci.workspace_at(ci.ROOT)
        self.workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        self.recorded = json.loads(ci.PLATFORM_SUITES_PATH.read_text())

    def rejected(self, message, workspace=None, workflow=None, recorded=None):
        with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            ci.validate_platforms(workspace or self.workspace, workflow or self.workflow,
                                  recorded or self.recorded)
        self.assertIn(message, err.getvalue())

    def test_every_recorded_suite_has_its_jobs(self):
        ci.validate_platforms(self.workspace, self.workflow, self.recorded)
        for job in ("macos", "windows"):
            self.assertLessEqual({"warpspec-gen/symmetry", "warpspec/conform", "warpspec/tlc",
                                  "warpspec/cache_eviction", "warpspec/symmetry", "warpspec/pipeline_cli"},
                                 set(self.recorded[job]))
            self.assertNotIn("warpspec/widen", self.recorded[job])
            self.assertFalse([s for s in self.recorded[job] if s.startswith("warpspec-metal/")])

    def test_a_suite_moved_without_a_job_is_refused(self):
        packages = dict(self.workspace.packages)
        for name, change in (("warpspec-gen", frozenset.difference), ("warpspec", frozenset.union)):
            package = packages[name]
            packages[name] = replace(package, suites=change(package.suites, {"pipeline_e2e"}))
        moved = SimpleNamespace(packages=packages)
        self.rejected("macos, and no job runs them there now: warpspec-gen/pipeline_e2e", moved)
        now = {job: [s.replace("warpspec-gen/pipeline_e2e", "warpspec/pipeline_e2e") for s in suites]
               for job, suites in self.recorded.items()}
        self.rejected("macos, and no job runs them there now: warpspec/pipeline_e2e", moved,
                      recorded=now)
        with patch.object(ci, "PLATFORM_CLI", (*ci.PLATFORM_CLI, "pipeline_e2e")):
            ci.validate_platforms(moved, self.workflow, now)

    def test_a_suite_dropped_from_either_platform_is_refused(self):
        with patch.object(ci, "PLATFORM_CLI", tuple(s for s in ci.PLATFORM_CLI if s != "conform")):
            self.rejected("ran on macos, and no job runs them there now: warpspec/conform")
        for system in ("macos", "windows"):
            jobs = ci.platform_jobs
            with patch.object(ci, "platform_jobs", lambda name, system=system: [
                    job for job in jobs(name) if name != system or job["part"] != "generator"]):
                self.rejected(f"ran on {system}, and no job runs them there now: warpspec-gen/")
            self.rejected(f"ci.yml's {system} job must run its part",
                          workflow=self.workflow.replace(f'run "{system}-$PART" $SHARD', "plan cli"))

    def test_a_new_platform_suite_has_to_be_recorded(self):
        self.rejected("add the macos suites to scripts/ci_platform_suites.json, so that they stay: "
                      "warpspec/alias",
                      recorded=self.recorded | {"macos": [s for s in self.recorded["macos"]
                                                         if s != "warpspec/alias"]})


class PlantedFailures(unittest.TestCase):
    """A failure planted in what a change can break fails a job the change selects"""

    @classmethod
    def setUpClass(cls):
        cls.workspace = ci.workspace_at(ci.ROOT)

    def caught(self, path, *broken, workspace=None):
        workspace = workspace or self.workspace
        with patch.object(ci, "workspace_at", return_value=workspace), \
                redirect_stderr(io.StringIO()):
            plan = ci.pr_plan({path})
        return failing(plan["matrix"]["include"], *broken), plan

    def without(self, package, dependency):
        """The workspace whose graph lacks one edge"""
        mutant = ci_impact.Workspace(ci.ROOT)
        owner = mutant.packages[package]
        mutant.packages[package] = replace(owner, **{
            kind: tuple(d for d in getattr(owner, kind) if d.name != dependency)
            for kind in ("links", "dev")})
        self.assertNotEqual(mutant.packages[package], owner)
        return mutant

    def test_the_planned_jobs_are_green_without_a_failure(self):
        self.assertEqual(self.caught("docs/schema/check-v1.json")[0], [])

    def test_an_edited_suite(self):
        failed, plan = self.caught("tests/tier0.rs", ("warpspec", "tier0"))
        self.assertRegex(failed[0], r"^cli \d/\d$")
        self.assertEqual(failed, [job["name"] for job in plan["matrix"]["include"]])

    def test_a_runtime_crate(self):
        for path, broken in [
            ("crates/store/src/lib.rs", ("warpspec-store", None)),
            ("crates/tableau/src/lib.rs", ("warpspec-tableau", None)),
            ("crates/cuda/src/lib.rs", ("warpspec-cuda", "nvrtc")),
        ]:
            with self.subTest(path):
                self.assertEqual(self.caught(path, broken)[0], ["crates"])

    def test_a_report_schema(self):
        schemas = sorted(ci.ROOT.glob("docs/schema/*.json"))
        self.assertTrue(schemas)
        for schema in schemas:
            failed, plan = self.caught(schema.relative_to(ci.ROOT).as_posix(), ("warpspec", "schema"))
            self.assertEqual(plan["scope"], "full")
            self.assertRegex(" ".join(failed), r"^cli \d/\d$")

    def test_an_audit_module(self):
        # xtask selects the module for its own source, which its `audit` tests hold
        names = sorted(ci.load_timings("soundness_audit"))
        planted = next(name for name in names if name.startswith("membership::"))
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp) / "modules"
            modules.write_text("membership\n")
            with redirect_stdout(io.StringIO()) as out:
                ci.main(["audit-matrix", str(modules)])
            shards, selected = (json.loads(line.split("=", 1)[1])
                                for line in out.getvalue().splitlines())
            self.assertEqual(selected, ["membership"])
            failed = []
            for shard in shards:
                with patch.object(ci, "listed", return_value=binary("soundness_audit", names)), \
                        patch.object(ci, "run_exact", side_effect=lambda _, mine, __:
                                     planted in mine and sys.exit(101)), \
                        redirect_stderr(io.StringIO()):
                    try:
                        ci.main(["affected-audit", str(modules), shard, "--full"])
                    except SystemExit:
                        failed.append(shard)
        self.assertEqual(len(failed), 1, failed)

    def test_a_fault_only_the_rustc_comparison_shows(self):
        gated = {(t.package, t.suite) for t in self.workspace.gated_by(ci.TEST_RUSTC)}

        def compared(jobs, workflow):
            found = defaultdict(set)
            for job in jobs:
                with patch.dict(os.environ, workflow_env(workflow)):
                    executed(job, lambda target: os.environ.get(ci.TEST_RUSTC) == "1"
                             and found[target].add(job["name"]))
            return found

        with patch.dict(os.environ):
            os.environ.pop(ci.TEST_RUSTC, None)
            # a green full batch says nothing about these
            self.assertEqual(compared(ci.linux_matrix(), "ci.yml"), {})
            nightly = compared(ci.linux_matrix(soundness_only=True), "soundness-audit.yml")
        self.assertLessEqual(gated, nightly.keys())
        self.assertEqual(nightly["warpspec", "tlc"], {"rustc-tlc 1/1"})
        self.assertEqual(len(nightly["warpspec", "conform"]), 1)

        rustc = [job for job in ci.linux_matrix(soundness_only=True) if job["part"] == "rustc-cli"]
        failed = failing(rustc, ("warpspec", "conform"), variables=workflow_env("soundness-audit.yml"))
        self.assertEqual(failed, sorted(nightly["warpspec", "conform"]))

    def test_the_crate_graph_matches_the_lockfiles(self):
        def edges(workspace):
            return {(p.name, d.name) for p in workspace.packages.values()
                    for d in (*p.links, *p.dev) if d.name in workspace.packages}

        members = {p.name for p in self.workspace.packages.values() if p.member}
        locked = set()
        for folder, owners in [(".", members), ("crates/host", {"warpspec-host"}),
                               ("xtask", {"xtask"}), ("xtask/fetch-corpus", {"fetch-corpus"})]:
            lock = tomllib.loads((ci.ROOT / folder / "Cargo.lock").read_text())
            locked |= {(p["name"], name) for p in lock["package"] if p["name"] in owners
                       for d in p.get("dependencies", [])
                       if (name := d.split()[0]) in self.workspace.packages}
        self.assertGreater(len(locked), 80)
        self.assertEqual(edges(self.workspace), locked)
        for package, dependency in sorted(locked):
            self.assertEqual(locked - edges(self.without(package, dependency)),
                             {(package, dependency)})

    def test_a_lost_edge_lets_a_planted_failure_through(self):
        for package, dependency, home, broken, job in [
            ("warpspec", "warpspec-cuda", "cuda", ("warpspec", None), f"cli 1/{ci.CLI_SHARDS}"),
            ("warpspec-gen", "warpspec-cranelift", "cranelift", ("warpspec-gen", None), "crates-gen"),
        ]:
            with self.subTest(package):
                path = f"crates/{home}/src/lib.rs"
                self.assertEqual(self.caught(path, broken)[0], [job])
                mutant = self.without(package, dependency)
                self.assertEqual(self.caught(path, broken, workspace=mutant)[0], [])
        path = "crates/tableau/src/lib.rs"
        self.assertTrue(self.caught(path)[1]["run_host"])
        mutant = self.without("warpspec-host", "warpspec-tableau")
        self.assertFalse(self.caught(path, workspace=mutant)[1]["run_host"])


class HiddenFailures(unittest.TestCase):
    def test_a_failing_command_hides_none_after_it_and_still_fails_the_job(self):
        failure = subprocess.CalledProcessError(101, "cargo")
        for part, shard in [("cache_eviction", None), ("xtask", None)]:
            with self.subTest(part):
                with patch.object(ci, "cargo") as passing, patch.object(ci, "cli_suites"), \
                        patch.object(ci, "test_targets", return_value=["cli"]):
                    ci.run(part, shard, [], False)
                with patch.object(ci, "cargo", side_effect=failure) as failing, \
                        patch.object(ci, "cli_suites"), \
                        patch.object(ci, "test_targets", return_value=["cli"]), \
                        self.assertRaises(subprocess.CalledProcessError):
                    ci.run(part, shard, [], False)
                self.assertGreater(passing.call_count, 1)
                self.assertEqual(failing.call_args_list, passing.call_args_list)


class ReleaseChecks(unittest.TestCase):
    """A push to master builds and checks the archives, and only a version tag publishes them"""

    def setUp(self):
        source = (ci.ROOT / ".github/workflows/release.yml").read_text()
        self.triggers, jobs = source.split("\njobs:\n")
        parts = re.split(r"^  ([\w-]+):$", jobs, flags=re.M)
        self.jobs = dict(zip(parts[1::2], parts[2::2]))

    def test_master_pushes_check_the_archives_and_the_packaged_install(self):
        self.assertRegex(self.triggers, r"\n  push:\n    branches:\n      - master\n    tags:")
        self.assertIn("github.ref == 'refs/heads/master'", self.jobs["crates-smoke"])
        for job in ("build-linux", "upload-assets"):
            condition = self.jobs[job].split("    runs-on:")[0]
            self.assertNotIn("refs/tags", condition)
            self.assertIn("github.event_name != 'workflow_dispatch'", condition)

    def test_a_branch_push_reaches_no_job_that_publishes(self):
        tagged = "startsWith(github.ref, 'refs/tags/v')"
        for job in ("create-release", "attach-linux", "soundness-audit"):
            self.assertIn(f"    if: {tagged}" if job != "attach-linux" else tagged, self.jobs[job])
        self.assertIn("needs.attach-linux.result == 'success'", self.jobs["release-record"])
        self.assertIn(f"dry-run: ${{{{ !{tagged} }}}}", self.jobs["upload-assets"])
        for job in ("publish-release", "npm-publish", "crates-publish"):
            self.assertIn("needs.release-record.result == 'success'", self.jobs[job])


class KeptSinceRelease(unittest.TestCase):
    """Each check against the previous release runs, and one that did not succeed stops the next release"""

    def setUp(self):
        self.workflows = {p.name: p.read_text() for p in (ci.ROOT / ".github/workflows").glob("*.yml")}
        self.release = self.workflows["release.yml"]

    def rejected(self, check, message, **changed):
        workflows = self.workflows | {f"{k.replace('_', '-')}.yml": v for k, v in changed.items()}
        with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            check(workflows)
        self.assertIn(message, err.getvalue())

    def test_a_reusable_workflow_needs_a_caller(self):
        ci.validate_callers(self.workflows)
        idle = {"soundness-audit", "fuzztla-nightly", "kept-answers"}
        for name in idle:
            call = f"uses: ./.github/workflows/{name}.yml"
            self.rejected(ci.validate_callers, f"no workflow calls {name}.yml",
                          **{other.removesuffix(".yml"): text.replace(call, "uses: ./.github/workflows/other.yml")
                             for other, text in self.workflows.items()})
        self.rejected(ci.validate_callers, "no workflow calls new.yml",
                      new="on:\n  workflow_call:\njobs:\n  # uses: ./.github/workflows/new.yml\n")

    def test_a_change_to_a_called_workflow_starts_the_release_checks(self):
        ci.validate_release_paths(self.workflows)
        for name in ("release", "soundness-audit", "kept-answers"):
            path = f"      - .github/workflows/{name}.yml\n"
            self.assertIn(path, self.release)
            for other in ("", f"      # - .github/workflows/{name}.yml\n"):
                self.rejected(ci.validate_release_paths, f"start release.yml on a change to {name}.yml\n",
                              release=self.release.replace(path, other))
        job = "  kept-answers:\n    uses: ./.github/workflows/fuzztla-nightly.yml\n"
        self.rejected(ci.validate_release_paths, "on a change to fuzztla-nightly.yml\n", release=self.release + job)
        self.rejected(ci.validate_release_paths, "on a change to fuzztla-nightly.yml\n",
                      kept_answers=self.workflows["kept-answers.yml"] + job)
        self.rejected(ci.validate_release_paths, "kept-answers.yml, release.yml, soundness-audit.yml\n",
                      release=self.release.replace("    paths:\n", "    paths-ignore:\n"))

    def test_only_pull_requests_and_master_save_a_cache(self):
        ci.validate_caches(self.workflows)
        saves = "github.event_name == 'pull_request' || github.ref == 'refs/heads/master'"
        rust = "      - uses: Swatinem/rust-cache@v2\n        with:\n          shared-key: x\n"
        save = "      - uses: actions/cache/save@v5\n"
        for step in (rust + "          save-if: false\n",
                     rust + f"          save-if: ${{{{ matrix.save && ({saves}) }}}}\n",
                     save + "        if: always() && github.ref == 'refs/heads/master'\n",
                     "      - uses: actions/cache/restore@v5\n"):
            ci.validate_caches({"new.yml": step})
        for step in (rust, save, rust + "          save-if: ${{ matrix.save }}\n",
                     rust + "          # save-if: false\n",
                     rust + f"          save-if: ${{{{ matrix.save && {saves} }}}}\n",
                     save + "        if: github.event_name == 'push'\n",
                     save + f"        if: always() || ({saves})\n",
                     save + "        if: false || always() && github.ref == 'refs/heads/master'\n"):
            with self.subTest(step):
                self.rejected(ci.validate_caches, "new.yml saves a cache for other branches", new=step)
        self.rejected(ci.validate_caches, "new.yml must restore and save in two steps",
                      new="      - name: Keep it\n        uses: actions/cache@v5\n")

    def test_nightly_and_release_run_each_check(self):
        ci.validate_kept(self.workflows)
        for name in ("nightly-soundness", "release"):
            source = self.workflows[f"{name}.yml"]
            for job in ci.KEPT_JOBS:
                message = f"{name}.yml needs a job {job} that can fail"
                self.rejected(ci.validate_kept, message, **{name: source.replace(f"\n  {job}:\n", "\n  other:\n")})
                self.rejected(ci.validate_kept, message, **{
                    name: source.replace(f"\n  {job}:\n", f"\n  {job}:\n    continue-on-error: true\n")})
            for command, weaker in [("check --release", "list"), ("      scope: full", "      scope: engines"),
                                    ('history --base "$base"', "history --help")]:
                self.assertIn(command, source)
                self.rejected(ci.validate_kept, f"{name}.yml needs a job", **{name: source.replace(command, weaker)})

    def test_the_release_names_each_check(self):
        for job in ("soundness-audit", *ci.KEPT_JOBS):
            message = f"release-record must need the success of {job}\n"
            success = f" && needs.{job}.result == 'success'"
            self.assertIn(success, self.release)
            self.rejected(ci.validate_kept, message, release=self.release.replace(success, ""))
            needs, end = re.search(r"  release-record:\n    needs: (\[[^]]*\])()", self.release).span(1)
            without = re.sub(rf"(?<=[ \n]){job}[,\]]", "x]", self.release[needs:end])
            self.rejected(ci.validate_kept, message, release=self.release[:needs] + without + self.release[end:])

    def runs(self, job, event, results):
        """Whether the `if:` of a job of release.yml holds with these results of the jobs it needs"""
        gate = ci.workflow_job(self.release, job).partition("    runs-on:")[0].partition("    if:")[2]
        text = re.sub(r"needs\.([\w-]+)\.result", lambda found: repr(results.get(found[1], "success")), gate)
        text = text.replace("needs.check-versions.outputs.tested-sha", "'sha'").replace("github.event_name", repr(event))
        text = text.replace("!cancelled()", "True").replace("&&", " and ").replace("||", " or ")
        text = " ".join(re.sub(r"^\s*>-|\$\{\{|\}\}", "", text).split())
        self.assertRegex(text, r"^(?:True|and|or|==|!=|'[\w-]*'|[() ])+$")
        return eval(text, {"__builtins__": {}})

    def test_a_check_that_did_not_succeed_stops_every_publisher(self):
        self.assertTrue(self.runs("release-record", "push", {}))
        for job in ("soundness-audit", *ci.KEPT_JOBS):
            for result in ("failure", "cancelled", "skipped"):
                self.assertFalse(self.runs("release-record", "push", {job: result}), (job, result))
        # a tag that is already published goes to npm and crates.io without them
        self.assertTrue(self.runs("release-record", "workflow_dispatch", dict.fromkeys(ci.KEPT_JOBS, "skipped")))
        for publisher in ("publish-release", "npm-publish", "crates-publish"):
            self.assertTrue(self.runs(publisher, "push", {}))
            for result in ("failure", "cancelled", "skipped"):
                self.assertFalse(self.runs(publisher, "push", {"release-record": result}), publisher)


class KaniPlan(unittest.TestCase):
    def test_a_first_harness_gets_a_job_and_a_mention_does_not(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for crate, source in [("tableau", "mod proofs {\n    #[kani::proof]\n    fn f() {}\n}"),
                                  ("gen", "// #[kani::proof]\nconst S: &str = \"kani::proof\";"),
                                  ("sema", "#[kani::proof_for_contract(f)]\nfn g() {}")]:
                (root / "crates" / crate / "proofs").mkdir(parents=True)
                (root / "crates" / crate / "proofs/p.rs").write_text(source)
                (root / "crates" / crate / "Cargo.toml").write_text(
                    f'[package]\nname = "warpspec-{crate}"\n')
            with redirect_stdout(io.StringIO()) as out:
                ci.kani_matrix(root)
            self.assertEqual(json.loads(out.getvalue().removeprefix("matrix=")), {"include": [
                {"package": "warpspec-tableau", "flags": "--no-default-features --jobs 2 --output-format terse"},
                {"package": "warpspec-sema", "flags": ""}]})
            (root / "crates/tableau/proofs/p.rs").unlink()
            (root / "crates/sema/proofs/p.rs").unlink()
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                ci.kani_matrix(root)

    def test_affected_kani_crates_follow_what_kani_builds(self):
        def affected(*paths):
            return ci.affected_kani_crates(ci.ROOT, set(paths))

        self.assertEqual(affected("crates/store/src/lib.rs"), ["gpu", "store"])
        self.assertEqual(affected("crates/intern/src/lib.rs"), ["gen"])
        self.assertEqual(affected("crates/syntax/src/lib.rs"), ["gen", "sema"])
        # a dev-dependency of gen and lir, and a dependency that tableau leaves out with its defaults
        self.assertEqual(affected("crates/interp/src/lib.rs"), [])
        self.assertNotIn("tableau", affected("crates/sema/src/lib.rs"))
        for path in (*ci.PROOF_INPUTS, ".github/workflows/kani.yml"):
            self.assertEqual(affected(path), ci.kani_crates(ci.ROOT), path)
        self.assertEqual(affected("README.md", ".github/workflows/miri.yml"), [])


class ProofTriggers(unittest.TestCase):
    """A change to what a proof or Miri run builds starts its workflow"""

    WORKSPACE = ci.workspace_at(ci.ROOT)
    WORKFLOWS = {name: (ci.ROOT / ".github/workflows" / name).read_text() for name in ("kani.yml", "miri.yml")}

    def refused(self, name, text, workspace=None):
        with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            ci.validate_proofs(workspace or self.WORKSPACE, {**self.WORKFLOWS, name: text})
        return err.getvalue()

    def test_each_path_is_needed_under_both_events(self):
        ci.validate_proofs(self.WORKSPACE, self.WORKFLOWS)
        # reading every source for harnesses takes most of a check
        kani = patch.object(ci, "kani_crates", return_value=ci.kani_crates(ci.ROOT))
        kani.start()
        self.addCleanup(kani.stop)
        for name, text in self.WORKFLOWS.items():
            paths = re.findall(r"      - '(.+)'\n", text)
            self.assertLessEqual({*ci.PROOF_INPUTS, "crates/intern/**", "crates/trace/**"}, set(paths))
            for path in set(paths):
                line = f"      - '{path}'\n"
                before, _, after = text.partition(line)
                self.assertIn(f"{name} must start on a change to {path}", self.refused(name, before + after))
                before, _, after = text.rpartition(line)
                self.assertIn(f"{name} must start on a change to {path}", self.refused(name, before + after))

    def test_a_new_dependency_of_a_proved_crate_must_start_the_workflow(self):
        workspace = ci.Workspace(ci.ROOT)
        store = workspace.packages["warpspec-store"]
        pcal = ci_impact.Dependency("warpspec-pcal", optional=False, features=True)
        for links, dev, workflows in (((pcal,), (), ["kani.yml", "miri.yml"]), ((), (pcal,), ["miri.yml"])):
            workspace.packages["warpspec-store"] = replace(store, links=links, dev=dev)
            for name in ("kani.yml", "miri.yml"):
                proofs = ci.kani_proofs(workspace) if name == "kani.yml" else \
                    ci.miri_proofs(workspace, self.WORKFLOWS[name])
                builds = any("warpspec-pcal" in proof.packages for proof in proofs.values())
                self.assertEqual(builds, name in workflows, (name, links, dev))
            self.assertIn(f"{workflows[0]} must start on a change to crates/pcal/**",
                          self.refused("kani.yml", self.WORKFLOWS["kani.yml"], workspace))

    def test_a_path_no_job_builds_is_refused(self):
        name = "miri.yml"
        text = self.WORKFLOWS[name].replace("      - 'crates/abi/**'\n",
                                            "      - 'crates/abi/**'\n      - 'crates/syntax/**'\n")
        self.assertIn("starts on crates/syntax/**", self.refused(name, text))

    def test_a_miri_job_builds_what_its_commands_name(self):
        jobs = ci.miri_proofs(self.WORKSPACE, self.WORKFLOWS["miri.yml"])
        self.assertEqual({job: sorted(name.removeprefix("warpspec-") for name in proof.packages)
                          for job, proof in jobs.items()},
                         {"miri-core": ["abi", "host", "intern", "store", "tableau", "trace", "value"],
                          "miri-tableau": ["tableau"]})
        name, command = "miri.yml", "cargo miri test --locked -p warpspec-intern"
        more = self.WORKFLOWS[name].replace(command, f"cargo miri test --locked -p warpspec-pcal\n          {command}")
        self.assertIn("crates/pcal/**", self.refused(name, more))
        renamed = self.WORKFLOWS[name].replace("outputs.run_core == 'true'", "outputs.run_cores == 'true'")
        self.assertIn("miri-core", self.refused(name, renamed))

    def plan(self, *paths):
        with patch.object(ci, "changed_since", return_value=set(paths)), redirect_stdout(io.StringIO()) as out:
            ci.main(["miri-plan", "--base", "BASE"])
        return [line.partition("=")[0] for line in out.getvalue().splitlines() if line.endswith("=true")]

    def test_the_miri_plan_follows_the_crates_each_job_builds(self):
        both = ["run_core", "run_tableau"]
        for path in (*ci.PROOF_INPUTS, ".github/workflows/miri.yml", "crates/tableau/src/gba.rs"):
            self.assertEqual(self.plan(path), both, path)
        for path in ("crates/trace/src/lib.rs", "crates/host/Cargo.lock", "crates/intern/src/lib.rs"):
            self.assertEqual(self.plan(path), ["run_core"], path)
        self.assertEqual(self.plan("scripts/miri_tableau.py"), ["run_tableau"])
        self.assertEqual(self.plan("crates/sema/src/lib.rs", "README.md"), [])
        with patch.object(ci, "changed_since", side_effect=subprocess.CalledProcessError(1, "git")), \
                redirect_stdout(io.StringIO()) as out:
            ci.miri_plan(ci.ROOT, "BASE")
        self.assertEqual(out.getvalue(), "run_core=true\nrun_tableau=true\n")


class JobShards(unittest.TestCase):
    def test_the_linux_jobs_of_a_full_batch(self):
        with redirect_stdout(io.StringIO()) as output:
            ci.main(["matrix"])
        jobs = json.loads(output.getvalue().removeprefix("matrix="))["include"]
        self.assertEqual([job["part"] for job in jobs],
                         ["crates-gen", "crates-lir", "crates", *["cli"] * 4,
                          "xtask", *["check"] * 3, "cache_eviction", "tlc"])
        cli = [job for job in jobs if job["part"] == "cli"]
        self.assertEqual([job["shard"] for job in cli], ["1/4", "2/4", "3/4", "4/4"])
        # those that restore no cache build nothing
        self.assertEqual({job["part"] for job in jobs if not job["cache"]},
                         ci.PREBUILT_CONSUMER_PARTS - {"xtask", "soundness_audit"})
        for key in {job["cache"] for job in jobs if job["cache"]}:
            savers = [job["name"] for job in jobs if job["cache"] == key and job["save"]]
            self.assertEqual(len(savers), 1, f"{key}: {savers}")
        suites = ["alias", "check", "cache_eviction", "soundness_audit", "tlc", "widen",
                  "cross_product", "upgrade", "cuda_matrix", "metal_matrix"]
        with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE=""), \
                patch.object(ci, "test_targets", return_value=suites), \
                patch.object(ci, "cargo") as cargo:
            with redirect_stderr(io.StringIO()):
                ci.main(["run", "cli", "1/4"])
            cargo.assert_called_once_with("test", "--locked", "--no-fail-fast", "-p", "warpspec",
                                          "--bins", "--test", "alias")
            cargo.reset_mock()
            ci.main(["run", "cache_eviction"])
            calls = cargo.call_args_list
            self.assertEqual([c.args[6] for c in calls], ["cross_product", "cache_eviction", "upgrade"])
            self.assertEqual(len({c.kwargs["env"]["WARPSPEC_TEST_CACHE_DIR"] for c in calls}), 3)
            self.assertEqual(["--test-threads=1" in c.args for c in calls], [False, True, False])

    def test_cli_shards_run_every_other_suite_once(self):
        elsewhere = {"check", "tlc", "soundness_audit", "cache_eviction", "upgrade",
                     "cross_product", "cuda_matrix", "metal_matrix"}
        suites = sorted(p.stem for p in (ci.ROOT / "tests").glob("*.rs"))
        recorded = set(ci.load_timings("cli"))
        self.assertLessEqual(recorded, set(suites) - elsewhere)
        suites = sorted([*suites, "a_new_suite"])
        ran, bins = [], 0
        with patch.object(ci, "test_targets", return_value=suites), \
                patch.object(ci, "cargo") as cargo, redirect_stderr(io.StringIO()):
            for k in range(1, 5):
                cargo.reset_mock()
                ci.main(["run", "cli", f"{k}/4"])
                cargo.assert_called_once()
                args = list(cargo.call_args.args)
                self.assertIn("--test", args)
                bins += args.count("--bins")
                ran += [args[i + 1] for i, arg in enumerate(args) if arg == "--test"]
            for shard in ([], ["5/4"], ["1/3"]):
                with self.assertRaises(SystemExit):
                    ci.main(["run", "cli", *shard])
        self.assertEqual(sorted(ran), sorted(set(suites) - elsewhere))
        self.assertEqual(bins, 1)

    def test_crate_jobs_run_every_library_crate_once(self):
        workspace = tomllib.loads((ci.ROOT / "Cargo.toml").read_text())["workspace"]
        manifests = {m for pattern in workspace["members"]
                     for m in ci.ROOT.glob(f"{pattern}/Cargo.toml")}
        manifests -= {ci.ROOT / path / "Cargo.toml" for path in workspace.get("exclude", [])}
        members = {tomllib.loads(m.read_text())["package"]["name"] for m in manifests}
        members |= {"warpspec", "warpspec-new-crate"}
        with redirect_stdout(io.StringIO()) as output:
            ci.main(["matrix"])
        jobs = json.loads(output.getvalue().removeprefix("matrix="))["include"]
        ran = []
        for job in (job for job in jobs if job["cache"] == "crates"):
            with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE=""), \
                    patch.object(ci, "cargo") as cargo:
                ci.main(["run", job["part"]])
            *builds, args = [list(call.args) for call in cargo.call_args_list]
            self.assertEqual(builds, [[*args, "--no-run"]] if job["save"] else [])
            self.assertEqual(args[:3], ["test", "--locked", "--no-fail-fast"])
            if job["part"] == "crates-lir":
                self.assertEqual(args[args.index("--features") + 1], "warpspec-lir/runner")
            named = {flag: {args[i + 1] for i, arg in enumerate(args) if arg == flag}
                     for flag in ("-p", "--exclude")}
            self.assertLessEqual(named["-p"] | named["--exclude"], members)
            self.assertNotEqual("--workspace" in args, bool(named["-p"]))
            ran += named["-p"] or members - named["--exclude"]
        self.assertEqual(sorted(ran), sorted(members - {"warpspec"}))
        for groups in ({"a": ("warpspec-gen",), "b": ("warpspec-gen",)}, {"a": ("warpspec",)}):
            with patch.object(ci, "CRATE_JOBS", groups), redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit):
                ci.validate_groups()

    def test_address_sanitizer_is_set_up_where_its_tests_run(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        step = workflow.split("- name: Ensure Clang can link AddressSanitizer\n")[1]
        parts = re.findall(r"matrix\.part == '([\w-]+)'", step.splitlines()[0])
        users = {tomllib.loads((path / "Cargo.toml").read_text())["package"]["name"]
                 for path in (ci.ROOT / "crates").iterdir()
                 for source in (path / "tests").rglob("*.rs")
                 if "-fsanitize=" in source.read_text()}
        self.assertIn("warpspec-lir", users)
        workspace = ci_impact.Workspace(ci.ROOT)
        self.assertEqual({crate for crate in users for part in ["crates", *ci.CRATE_JOBS]
                          if any(t.package == crate for t in ci.part_targets(workspace, part, ""))
                          and part not in parts}, set())

    def platform_runs(self, system, part, shard=None, failing=lambda args: False):
        """The cargo commands of a macOS or Windows job, and the shards of tlc.rs among them"""
        ran = []

        def cargo(*args, **_):
            ran.append(args)
            if failing(args):
                raise subprocess.CalledProcessError(101, "cargo")

        with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE=""), patch.object(ci, "cargo", cargo), \
                patch.object(ci, "run_shard", lambda part, shard, *_: ran.append((part, shard))):
            try:
                ci.main(["run", f"{system}-{part}", *([shard] if shard else [])])
            except subprocess.CalledProcessError:
                ran.append("failed")
        return ran

    def test_each_platform_job_builds_once_and_the_shards_run_every_unit_once(self):
        for system, serial in (("macos", 1), ("windows", 0)):
            units, n = [], ci.PLATFORM_SHARDS[system]
            for k in range(1, n + 1):
                runs = self.platform_runs(system, "cli", f"{k}/{n}")
                built = [args for args in runs if args[-1] == "--no-run"]
                self.assertEqual(runs[:len(built)], built)
                ran = runs[len(built):]
                # one build for warpspec's suites, and one more for the Metal crate's tests
                self.assertEqual(len([args for args in built if "--lib" not in args]), 1, system)
                self.assertEqual({arg for args in ran for flag, arg in zip(args, args[1:])
                                  if flag == "--test"} | {"tlc" for args in ran if args[0].endswith("-tlc")},
                                 {arg for args in built for flag, arg in zip(args, args[1:])
                                  if flag == "--test"})
                for args in ran:
                    if args[0] != "test":
                        units.append(args)
                        continue
                    command = " ".join(args)
                    self.assertIn("--no-fail-fast", command)
                    self.assertEqual("--skip metal" in command, system == "macos", command)
                    self.assertEqual("--test-threads=1" in command,
                                     bool(serial) and "cache_eviction" in command)
                    self.assertEqual("--skip real_rustc" in command, "--lib" not in command)
                    units += re.findall(r"--test (\w+)|(--bins|-p warpspec-metal --lib)", command)
            self.assertEqual(sorted(map(str, units)), sorted(map(str, [
                *((suite, "") for suite in ci.PLATFORM_CLI), ("", "--bins"),
                *([("", "-p warpspec-metal --lib")] if system == "macos" else []),
                *((f"{system}-tlc", f"{k}/{t}") for t in [ci.SHARDED_PARTS[f"{system}-tlc"][1]]
                  for k in range(1, t + 1))])), system)

    def test_a_focused_platform_job_runs_the_suites_that_differ_by_system(self):
        mac = "test --locked --no-fail-fast -p "
        slow = ["cache_eviction", "upgrade"]
        for system, suites in (("macos", ci.PLATFORM_CORE), ("windows", [*ci.PLATFORM_CORE, *slow])):
            runs = [" ".join(args) for args in self.platform_runs(system, "core") if args[-1] != "--no-run"]
            self.assertIn(mac + "warpspec-cachefile", runs)
            self.assertEqual(mac + "warpspec-gen --lib" in runs, system == "macos")
            self.assertEqual(mac + "warpspec -p warpspec-metal --lib -- --skip metal" in runs,
                             system == "macos")
            named = next(run for run in runs if "--bins" in run)
            self.assertEqual(re.findall(r"--test (\w+)", named), sorted(suites))

    def test_the_generator_has_a_platform_job_of_its_own(self):
        for system in ("macos", "windows"):
            self.assertEqual(self.platform_runs(system, "generator")[1:],
                             [("test", "--locked", "--no-fail-fast", "-p", "warpspec-gen",
                               "-p", "warpspec-cachefile")])

    def test_a_cache_is_kept_once_everything_is_built(self):
        with tempfile.TemporaryDirectory() as tmp:
            variables = Path(tmp) / "env"
            for system, part, shard, broken, kept in [
                    ("windows", "cli", "1/2", lambda args: False, True),
                    ("windows", "cli", "2/2", lambda args: "--no-run" not in args, True),
                    ("macos", "generator", None, lambda args: "--no-run" in args, False)]:
                variables.write_text("")
                with patch.dict(os.environ, GITHUB_ENV=str(variables)):
                    runs = self.platform_runs(system, part, shard, broken)
                self.assertEqual(variables.read_text(), "CACHE_ON_FAILURE=true\n" * kept)
                self.assertEqual(runs[-1] == "failed", any(broken(args) for args in runs[:-1]))

    def test_platform_jobs_wait_for_no_linux_job(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        for system in ("macos", "windows"):
            block = workflow.split(f"\n  {system}:\n")[1].split("\n    steps:\n")[0]
            self.assertIn("    needs: [preflight, choose-runner, test-plan]\n", block)
            self.assertIn(f"include: ${{{{ fromJSON(needs.test-plan.outputs.{system}_matrix) }}}}", block)

    def test_platform_loads_are_balanced_around_the_longest_unit(self):
        for system in ("macos", "windows"):
            timings = ci.load_timings(f"{system}-cli")
            self.assertEqual(set(timings), set(ci.platform_units(system)))
            loads = [sum(timings[unit] for unit in shard) for shard in ci.platform_shards(system)]
            self.assertLess(max(loads), 1.05 * max(*timings.values(), sum(loads) / len(loads)))

    def test_each_windows_tlc_shard_runs_its_part_of_the_plan(self):
        names = list("abcdefghijklm")
        tests = binary("tlc", names)
        with patch.object(ci, "listed", return_value=tests) as listed, \
                patch.object(ci, "run_exact") as run, redirect_stdout(io.StringIO()) as plan, \
                redirect_stderr(io.StringIO()):
            ci.main(["plan", "windows-tlc"])
            listed.assert_called_once_with("tlc")
            for i, shard in enumerate(("1/3", "2/3", "3/3")):
                mine = names[i::3]
                ci.main(["run", "windows-tlc", shard, "--", "--quiet"])
                run.assert_called_once_with(tests, mine, ["--quiet"])
                run.reset_mock()
                expected = f"tlc {shard}: {len(mine)} tests\n"
                self.assertIn(expected + "".join(f"  {name}\n" for name in mine), plan.getvalue())

    def test_windows_weights_drive_execution_and_cover_new_tests(self):
        timings = ci.load_timings("windows-tlc")
        self.assertEqual(len(timings), 123)
        names = sorted([*timings, "untimed"])
        expected = ci.shards(names, 3, timings)
        loads = [sum(timings.get(name, statistics.median(timings.values())) for name in bucket)
                 for bucket in expected]
        self.assertLess(max(loads), 1.05 * min(loads))
        with patch.object(ci, "listed", return_value=binary("tlc", names)), \
                patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()):
            for k in range(1, 4):
                ci.main(["run", "windows-tlc", f"{k}/3"])
        actual = [call.args[1] for call in run.call_args_list]
        self.assertEqual(actual, expected)
        self.assertEqual(sorted(name for group in actual for name in group), names)

    def test_the_run_on_a_mac_holds_what_hosted_macos_skips(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        [alias] = [run for run in self.metal_runs(workflow) if "--test alias" in run]
        self.assertTrue(alias.endswith(" -- metal"))
        for suite in {*ci.PLATFORM_CLI, "tlc"} - {"alias"}:
            source = (ci.ROOT / "tests" / f"{suite}.rs").read_text()
            self.assertNotRegex(source, r"(?m)^\s*(?:fn|mod)\s+\w*metal\w*\b", suite)
        self.assertIn("matrix.part == 'metal' && needs.choose-runner.outputs.macos", workflow)

    def metal_runs(self, workflow):
        step = workflow.split("      - name: Run the Metal tests\n")[1].split("\n\n")[0]
        return re.findall(r"^ +(cargo test .*)$", step, re.M)

    def test_the_run_on_a_mac_ignores_nothing_and_every_filter_finds_a_test(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        releasing = (ci.ROOT / "docs/releasing.md").read_text()
        built = workflow.split("      - name: Build the Metal tests\n")[1].split("\n\n")[0]
        binaries = 0
        for run in self.metal_runs(workflow):
            selection, _, arguments = run.partition(" -- ")
            suites = re.findall(r"--test (\w+)", selection)
            self.assertTrue(all(f"--test {suite}" in built for suite in suites), run)
            sources = [(ci.ROOT / "tests" / f"{suite}.rs").read_text() for suite in suites]
            if not suites:
                self.assertIn("-p warpspec-metal --tests", built)
                sources = [path.read_text() for path in (ci.ROOT / "crates/metal/tests").glob("*.rs")]
                binaries += 1
            binaries += len(sources)
            filters = [word for word in arguments.split() if not word.startswith("--")]
            for word in filters:
                self.assertRegex("".join(sources), rf"(?m)^\s*(?:fn|mod) \w*{word}", run)
            if not filters:
                self.assertIn("--include-ignored", arguments)
        self.assertIn(f'" -eq {binaries}\n', releasing)
        self.assertIn(f"- {binaries} test binaries passed", releasing)

    def test_no_metal_test_that_did_not_run_shows_as_passed(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        releasing = (ci.ROOT / "docs/releasing.md").read_text()
        sources = ci.metal_sources()
        ci.validate_metal(workflow, releasing, sources)
        hosted = "matrix.part == 'metal' && runner.environment == 'self-hosted'"
        quiet = {
            "let Ok(gpu) = Gpu::new() else { return; };": True,
            "if Gpu::new().is_err() { return; }": True,
            'eprintln!("skipped: no Metal device");': True,
            'let gpu = Gpu::new().expect("a Metal device");': False,
        }
        for planted, refused in [
            ((workflow.replace(hosted, "matrix.part == 'metal' && steps.metal.outputs.supported == 'true'"),
              releasing, sources), "on a hosted Mac"),
            ((workflow.replace(" --no-run -p warpspec-metal", " -p warpspec-metal"), releasing, sources),
             "on a hosted Mac"),
            ((workflow, releasing.replace("--test alias -- metal", "--test alias"), sources), "the same Metal tests"),
            *(((workflow, releasing, sources | {"tests/new.rs": text}), "tests/new.rs" if bad else None)
              for text, bad in quiet.items()),
        ]:
            with redirect_stderr(io.StringIO()) as log:
                if refused:
                    with self.assertRaises(SystemExit):
                        ci.validate_metal(*planted)
                    self.assertIn(refused, log.getvalue())
                else:
                    ci.validate_metal(*planted)

    def test_no_cuda_test_that_did_not_run_shows_as_passed(self):
        releasing = (ci.ROOT / "docs/releasing.md").read_text()
        sources = ci.cuda_sources()
        ci.validate_cuda(releasing, sources)
        live = sources["crates/cuda/tests/live.rs"]
        ignore = '#[ignore = "needs NVRTC: run with --ignored where it is installed"]'
        skips = "has to fail, not skip"
        quiet = {
            "let Ok(nvrtc) = Nvrtc::load() else { return; };": True,
            "let probe = Driver::load().and_then(|d| d.device(0));": True,
            "let Some(ptxas) = ptxas() else { return };": True,
            'if v["error"]["kind"] == "gpu_unavailable" { return; }': True,
            'eprintln!("no NVRTC on this machine ({e}): its half is skipped");': True,
            'let dev = Driver::load().and_then(|d| d.device(0)).unwrap_or_else(|e| panic!("{e}"));': False,
            'let nvrtc = Nvrtc::load().expect("NVRTC");': False,
            'assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");': False,
            'eprintln!("skipped: no TLC (set TLA2TOOLS_JAR) or no java");': False,
        }
        for text, tests, refused in [
            *((releasing, {"tests/new.rs": text}, skips if bad else None) for text, bad in quiet.items()),
            (releasing, {"tests/new.rs": ignore}, "warpspec new"),
            (releasing, {"crates/gen/src/new.rs": ignore}, "warpspec-gen --lib"),
            (releasing, {"crates/cuda/tests/live.rs": live.replace("#[ignore", "#[cfg")}, "warpspec-cuda live"),
            (releasing.replace(" --test live", ""), {}, "warpspec-cuda live"),
            (releasing.replace(" -- --ignored --test-threads=1", " -- --test-threads=1"), {}, "every ignored test"),
        ]:
            with self.subTest(text=text[:60], tests=list(tests.values())), redirect_stderr(io.StringIO()) as log:
                if refused:
                    with self.assertRaises(SystemExit):
                        ci.validate_cuda(text, sources | tests)
                    self.assertIn(refused, log.getvalue())
                else:
                    ci.validate_cuda(text, sources | tests)

    def test_the_cuda_run_expects_every_binary_it_starts(self):
        releasing = (ci.ROOT / "docs/releasing.md").read_text()
        binaries = sum(len(re.findall(r" --(?:test|lib)\b", run.partition(" -- ")[0]))
                       for run in ci.gpu_runs(releasing, "CUDA"))
        expected = re.findall(r'cuda\S*\.log"\)" -eq ([1-9]\d*)\n', releasing)
        self.assertEqual(sum(map(int, expected)), binaries)
        self.assertIn(f"- {expected[0]} test binaries passed in the first log and {expected[1]} in the second", releasing)

    def test_hosted_macos_skips_every_unit_test_that_opens_a_metal_device(self):
        opens = []
        for path in sorted((ci.ROOT / "crates/metal/src").rglob("*.rs")):
            for test in path.read_text().split("#[test]\n")[1:]:
                body = test.split("\n    }\n")[0]
                if "Gpu::new()" in body:
                    opens.append(re.search(r"fn (\w+)", body)[1])
        self.assertIn("metal_clears_every_piece", opens)
        self.assertEqual([name for name in opens if "metal" not in name], [])

    def test_macos_runs_every_eligible_tlc_test_once(self):
        names = list("abcdefg")
        full = [*names, "metal_case", "cold_real_rustc"]
        tests = binary("tlc", full)
        with patch.object(ci, "listed", return_value=tests), patch.object(ci, "run_exact") as run:
            for shard in ("1/2", "2/2"):
                ci.main(["run", "macos-tlc", shard])
        self.assertEqual(len(run.call_args_list), 2)
        self.assertEqual([call.args[0] for call in run.call_args_list], [tests] * 2)
        self.assertEqual(sorted(n for call in run.call_args_list for n in call.args[1]), names)

    def test_the_rustc_job_leaves_out_only_the_cells_of_other_backends(self):
        source = (ci.ROOT / "tests/cross_product.rs").read_text()
        cells = re.findall(r'^    (\w+): &\w+, (?:"(\w+)"|AUTO_COLD);$', source, re.M)
        self.assertEqual(len(cells), 12)
        rustc = [name for name, backend in cells if backend == "rustc"]
        others = re.findall(r"^ *#\[test\]\n *fn (\w+)\(", source, re.M)
        self.assertIn("four_workers_keep_the_recorded_first_failure", others)
        names = [*(name for name, _ in cells), *others, "a_new_test"]
        tests = binary("cross_product", names)
        with patch.object(ci, "listed", return_value=tests), patch.dict(os.environ), \
                patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()):
            ci.main(["run", "rustc-cross_product", "1/1"])
        self.assertEqual(len(rustc), 4)
        self.assertCountEqual(run.call_args.args[1], [*rustc, *others, "a_new_test"])

    def test_invalid_shards_and_filters_stop_before_listing(self):
        for args in [[], ["bad"], ["0/3"], ["4/3"], ["1/6"], ["1/3", "--", "filter"],
                     ["1/3", "--", "--skip", "a"], ["1/3", "--", "--ignored"]]:
            with self.subTest(args=args), patch.object(ci, "listed") as listed, \
                    redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                ci.main(["run", "windows-tlc", *args])
            self.assertEqual(error.exception.code, 2)
            listed.assert_not_called()

    def test_ignored_tlc_test_fails_the_shard(self):
        with patch.object(ci, "listed", return_value=binary("tlc", list("abcdef"))), \
                patch.object(ci.subprocess, "Popen") as process, redirect_stdout(io.StringIO()), \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            process.return_value.stdout = [
                "test result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 5 filtered out\n"
            ]
            process.return_value.wait.return_value = 0
            ci.main(["run", "windows-tlc", "1/3"])
        self.assertEqual(error.exception.code, 2)


class ShardPlans(unittest.TestCase):
    def test_plan_and_shard_agree(self):
        tests = binary("check", list("abcdefghij"))
        with patch.object(ci, "listed", return_value=tests), \
                redirect_stdout(io.StringIO()) as plan, patch.object(ci, "run_exact") as run:
            ci.main(["plan", "check"])
            ci.main(["run", "check", "2/3"])
        self.assertIn("check 2/3: 3 tests\n  b\n  e\n  h\n", plan.getvalue())
        run.assert_called_once_with(tests, ["b", "e", "h"], ["--test-threads=1"])

    def test_affected_audit_shards_and_skips_empty_shards(self):
        import tempfile
        from pathlib import Path

        names = ["a::t1", "a::t2", "b::t1", "c::t1"]
        with tempfile.TemporaryDirectory() as tmp:
            mod_file = Path(tmp) / "modules"
            mod_file.write_text("a\nb\n")
            tests = binary("soundness_audit", names)
            with patch.object(ci, "listed", return_value=tests), \
                    patch.object(ci, "run_exact") as run, redirect_stderr(io.StringIO()):
                ci.main(["affected-audit", str(mod_file), "1/4"])
                run.assert_called_once_with(
                    tests, ["a::t1"], ["--test-threads=2"]
                )
                run.reset_mock()
                ci.main(["affected-audit", str(mod_file), "4/4"])
                run.assert_not_called()


class TimingWeightedShards(unittest.TestCase):
    def test_full_and_affected_plans_cover_each_name_once(self):
        for suite in ("tlc", "soundness_audit"):
            timings = {f"case::{i:02}": i + 1 for i in range(80)}
            names = sorted([*timings, "new::untimed"])
            for selected in (names, names[::3]):
                split = ci.shards(selected, ci.ALL_SHARDED[suite], timings)
                flat = [name for shard in split for name in shard]
                self.assertTrue(all(split))
                self.assertEqual(len(flat), len(selected))
                self.assertEqual(len(set(flat)), len(flat))
                self.assertEqual(sorted(flat), selected)
                self.assertIn(max(selected, key=lambda n: timings.get(n, 0)), split[0])
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                ci.shards(["a", "a"], 2, timings)

    def test_audit_matrix_keeps_fixed_checks_and_limits_workers(self):
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp) / "modules"
            weights = {f"m{i}::test": 40 for i in range(36)}
            for count, expected in [(0, 1), (1, 1), (4, 2), (36, 18)]:
                modules.write_text("".join(f"m{i}\n" for i in range(count)))
                with patch.object(ci, "load_timings", return_value=weights), redirect_stdout(io.StringIO()) as out:
                    ci.main(["audit-matrix", str(modules)])
                shards = json.loads(out.getvalue().splitlines()[0].split("=", 1)[1])
                self.assertEqual(shards, [f"{i+1}/{expected}" for i in range(expected)])

    def test_large_module_uses_multiple_workers(self):
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp) / "modules"
            modules.write_text("startup\n")
            for timings, expected in [({}, 11), ({"startup::slow": 50, "other::case": 50}, 18)]:
                with patch.object(ci, "load_timings", return_value=timings), \
                        patch.object(ci, "audit_test_count", return_value=41), \
                        redirect_stdout(io.StringIO()) as out:
                    ci.audit_matrix(modules)
                shards = json.loads(out.getvalue().splitlines()[0].split("=", 1)[1])
                self.assertEqual(len(shards), expected)

    def test_macro_module_uses_recorded_test_count_for_workers(self):
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp) / "modules"
            modules.write_text("exit_codes\n")
            timings = {f"exit_codes::case_{i}": 10.0 for i in range(12)}
            timings["other::case"] = 10.0
            with patch.object(ci, "load_timings", return_value=timings), \
                    patch.object(ci, "audit_test_count", return_value=1), \
                    redirect_stdout(io.StringIO()) as out:
                ci.audit_matrix(modules)
            shards = json.loads(out.getvalue().splitlines()[0].split("=", 1)[1])
            self.assertEqual(len(shards), 12)

    def test_gpu_suites_must_exist_and_stay_out_of_cpu_jobs(self):
        cpu = set(ci.ALL_SHARDED) | ci.SEPARATE_CLI | ci.SERIAL_CLI
        for suite in ["cuda_matrix", "metal_matrix"]:
            others = sorted(cpu | (ci.GPU_ONLY_SUITES - {suite}))
            with patch.object(ci, "test_targets", return_value=others), \
                    redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                ci.cli_suites()
            self.assertIn(suite, err.getvalue())
            with patch.object(ci, "CLI_JOBS", {"cli": (suite,)}), \
                    redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                ci.validate_groups()
            self.assertIn(suite, err.getvalue())

    def test_validate_groups_rejects_duplicate_cli_jobs_suites(self):
        with patch.object(ci, "CLI_JOBS", {"a": ("upgrade",), "b": ("upgrade",)}), \
                redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as exit_err:
            ci.validate_groups()
        self.assertEqual(exit_err.exception.code, 2)
        self.assertIn("duplicated across CLI_JOBS", err.getvalue())

    def test_audit_rejects_ignored_tests(self):
        with patch.object(ci.subprocess, "Popen") as process, redirect_stdout(io.StringIO()), \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            process.return_value.stdout = [
                "test result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out\n"
            ]
            process.return_value.wait.return_value = 0
            ci.run_exact(binary("soundness_audit", ["a::case"]), ["a::case"], [])

    def test_soundness_audit_has_no_ignored_tests(self):
        ci.validate_audit(ci.ROOT / "tests")

    def test_cli_measured_loads_stay_balanced(self):
        timings = ci.load_timings("cli")
        suites = sorted(p.stem for p in (ci.ROOT / "tests").glob("*.rs"))
        with patch.object(ci, "test_targets", return_value=suites):
            split = ci.cli_shards()
            with redirect_stdout(io.StringIO()) as output:
                ci.main(["plan", "cli"])
            listed = [line.strip() for line in output.getvalue().splitlines() if line.startswith("  ")]
            self.assertEqual(listed, [name for group in split for name in group])
        self.assertEqual(len(split), 4)
        slowest = sorted(timings, key=timings.get)[-4:]
        self.assertEqual(len({i for i, group in enumerate(split) if set(group) & set(slowest)}), 4)
        fallback = statistics.median(timings.values())
        loads = [sum(timings.get(name, fallback) for name in group)
                 for group in split]
        self.assertLess(max(loads), 1.05 * min(loads))

    def test_the_recorded_audit_times_leave_no_shard_idle(self):
        suite = "soundness_audit"
        self.enterContext(patch.dict(os.environ, {ci.TEST_RUSTC: "1"}))
        timings = ci.load_timings(suite)
        split = ci.suite_shards(suite, sorted(timings), ci.ALL_SHARDED[suite], timings)
        self.assertEqual(sorted(n for shard in split for n in shard), sorted(timings))
        # a shard ends no sooner than its longest test, nor than its threads share the work
        ends = [max(sum(timings[n] for n in group) / ci.SHARD_THREADS[suite], *(timings[n] for n in group), 0)
                for group in split]
        self.assertGreater(min(ends), 0.95 * statistics.median(ends))

    def test_audit_isolates_the_longest_case_and_balances_the_rest(self):
        suite = "soundness_audit"
        self.enterContext(patch.dict(os.environ, {ci.TEST_RUSTC: "1"}))
        timings = ci.load_timings(suite)
        longest = max(timings, key=timings.get)
        # longer than each other shard takes on both its threads
        timings[longest] = 1.2 * sum(timings.values()) / 34
        self.enterContext(patch.object(ci, "load_timings", return_value=timings))
        fallback = statistics.median(timings.values())
        names = sorted([*timings, *(f"new::{i}" for i in range(150))])
        split = ci.suite_shards(suite, names, ci.ALL_SHARDED[suite], timings)
        self.assertEqual(len(split), 18)
        self.assertEqual(sorted(n for shard in split for n in shard), names)
        self.assertIn([longest], split)
        loads = [sum(timings.get(n, fallback) for n in group)
                 for group in split if longest not in group]
        self.assertLess(max(loads), 1.05 * min(loads))
        self.assertLess(max(loads), 2 * timings[longest])
        with tempfile.TemporaryDirectory() as tmp:
            modules = Path(tmp) / "modules"
            modules.write_text(longest.split("::")[0] + "\n")
            with redirect_stdout(io.StringIO()) as output:
                ci.audit_matrix(modules)
            workers = json.loads(output.getvalue().splitlines()[0].split("=", 1)[1])
            self.assertGreaterEqual(len(workers), 2)
            tests = binary(suite, names)
            with patch.object(ci, "listed", return_value=tests), patch.object(ci, "run_exact") as run:
                ci.main(["affected-audit", str(modules), workers[0], "--full"])
                run.assert_called_once_with(tests, [longest], ["--test-threads=2"])

    def test_lpt_isolates_heavy_tests_and_covers_all_once(self):
        names = ["a_heavy", "b_heavy", "c_med", "d_med", "e_fast", "f_fast", "g_new"]
        timings = {
            "a_heavy": 1000.0,
            "b_heavy": 900.0,
            "c_med": 400.0,
            "d_med": 350.0,
            "e_fast": 50.0,
            "f_fast": 25.0,
        }
        split = ci.shards(names, 3, timings)
        self.assertEqual(sorted(n for shard in split for n in shard), names)
        # heaviest two tests land in separate shards; shard 0 stays just a_heavy
        self.assertEqual(split[0], ["a_heavy"])
        self.assertEqual(split[1], ["b_heavy", "e_fast", "f_fast"])
        self.assertEqual(split[2], ["c_med", "d_med", "g_new"])

    def test_checked_in_check_timings_are_valid_and_balanced(self):
        timings = ci.load_timings("check")
        self.assertGreaterEqual(len(timings), 200)
        names = sorted(timings)
        split = ci.shards(names, ci.SHARDED["check"], timings)
        self.assertEqual(sorted(n for shard in split for n in shard), names)
        loads = [sum(timings[n] for n in shard) for shard in split]
        self.assertLess(max(loads), 1.05 * min(loads))

    def test_invalid_timing_entry_fails_fast(self):
        import tempfile
        from pathlib import Path

        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.json"
            bad.write_text(json.dumps({"check": {"t1": -5}}))
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as err:
                ci.load_timings("check", bad)
        self.assertEqual(err.exception.code, 2)

    def test_every_job_unpacks_the_binaries_build_linux_packed(self):
        workflows = [(ci.ROOT / ".github/workflows" / name).read_text()
                     for name in ("ci.yml", "soundness-audit.yml")]
        unpacks = [shlex.split(line) for text in workflows for line in text.splitlines()
                   if "tar -I" in line]
        downloads = re.compile(r"uses: actions/download-artifact.*\n +with:\n +name: (?:linux|audit)-test-bins\n")
        self.assertEqual(len(unpacks), sum(len(downloads.findall(text)) for text in workflows))
        suites = {"alias", "check"}
        with tempfile.TemporaryDirectory() as tmp:
            root, archive = Path(tmp) / "repo", Path(tmp) / "linux-test-bins.tar.zst"
            deps = root / "target/ci-test/deps"
            deps.mkdir(parents=True)
            lines = []
            for name, kind, test, path in [
                    ("warpspec", "bin", False, deps.parent / "warpspec"),
                    ("warpspec", "bin", True, deps / "warpspec-1"),
                    *((suite, "test", True, deps / f"{suite}-1") for suite in sorted(suites))]:
                path.write_text(f"#!/bin/sh\necho {path.name}\n")
                path.chmod(0o755)
                lines.append(json.dumps({"reason": "compiler-artifact", "executable": str(path),
                                         "target": {"name": name, "kind": [kind]},
                                         "profile": {"test": test}}))
            with patch.object(ci, "ROOT", root), patch.object(ci, "cli_suites", return_value=suites), \
                    patch.object(ci, "cargo", return_value="\n".join(lines)), \
                    patch.object(ci, "head_commit", return_value="a" * 40):
                ci.build_linux_bins(str(archive))
            self.assertEqual(sorted(p.name for p in Path(tmp).iterdir()), [archive.name, "repo"])
            for n, argv in enumerate(unpacks):
                checkout = Path(tmp) / f"checkout{n}"
                checkout.mkdir()
                subprocess.run([arg.replace("$RUNNER_TEMP", tmp) for arg in argv], cwd=checkout, check=True)
                manifest = json.loads((checkout / "prebuilt-manifest.json").read_text())
                self.assertEqual(manifest["commit_sha"], "a" * 40)
                self.assertEqual(set(manifest["suites"]), {*suites, ci.UNIT_TESTS})
                for rel in (manifest["warpspec"], *manifest["suites"].values()):
                    ran = subprocess.run([checkout / rel], capture_output=True, text=True, check=True)
                    self.assertEqual(ran.stdout, f"{Path(rel).name}\n")

    def test_the_inventory_step_takes_only_an_xtask_of_its_own_commit(self):
        workflow = (ci.ROOT / ".github/workflows/ci.yml").read_text()
        step = workflow.split("- name: Check the Linux release inventory\n", 1)[1].split("      - name:", 1)[0]
        script = textwrap.dedent(step.split("run: |\n", 1)[1])
        with tempfile.TemporaryDirectory() as tmp:
            root, kept = Path(tmp) / "repo", Path(tmp) / "xtask-bin"
            (root / "results").mkdir(parents=True)
            kept.mkdir()
            (root / "results/release-inventory.json").write_text("the list\n")
            git = ("git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-C", str(root))
            for args in (("init", "-q"), ("add", "."), ("commit", "-qm", "one")):
                subprocess.run([*git, *args], check=True)
            head = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout

            def outcome(commit, listed):
                (kept / "commit").write_text(commit)
                (kept / "xtask").write_text(f"#!/bin/sh\necho \"{listed}\"\n")
                (kept / "xtask").chmod(0o644)
                return subprocess.run(["bash", "-e", "-c", script], cwd=root, capture_output=True,
                                      env=os.environ | {"RUNNER_TEMP": tmp}).returncode

            self.assertEqual(outcome(head, "the list"), 0)
            self.assertEqual(outcome("b" * 40 + "\n", "the list"), 1)
            self.assertEqual(outcome(head, "another list"), 1)

    def test_prebuilt_manifest_bypasses_cargo_build_and_profile_forwards(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cli = root / "target/ci-test/warpspec"
            exe = root / "target/ci-test/deps/check-123"
            cli.parent.mkdir(parents=True)
            exe.parent.mkdir(parents=True)
            cli.write_text("#!/bin/sh\n")
            exe.write_text("#!/bin/sh\n")
            manifest = root / "prebuilt-manifest.json"
            built = {"warpspec": "target/ci-test/warpspec",
                     "suites": {"check": "target/ci-test/deps/check-123"}}
            suites = built["suites"] | {"alias": "target/ci-test/deps/alias-1",
                                        "cross_product": "target/ci-test/deps/alias-1",
                                        "cache_eviction": "target/ci-test/deps/alias-1"}
            (exe.parent / "alias-1").write_text(f'#!/bin/sh\necho "$@" >> {root}/ran\nexit 3\n')
            (exe.parent / "alias-1").chmod(0o755)
            (root / "tests").mkdir()
            (root / "tests/cross_product.rs").write_text('packed_on_rustc: &PACKED, "rustc";')
            manifest.write_text(json.dumps(built | {"commit_sha": "a" * 40, "suites": suites}))
            with patch.object(ci, "ROOT", root), patch.object(ci, "cargo") as cargo, \
                    patch.object(ci, "head_commit", return_value="a" * 40), \
                    patch.dict(os.environ, WARPSPEC_PREBUILT_MANIFEST=str(manifest)), \
                    redirect_stderr(io.StringIO()), self.assertRaises(subprocess.CalledProcessError), \
                    ci.every_command() as attempt:
                ci.run_suites(attempt, ["alias", "cross_product", "cache_eviction"], ["--quiet"])
            cargo.assert_not_called()
            # a suite runs after one that failed, and where it has to, one test at a time
            self.assertEqual((root / "ran").read_text(),
                             "--quiet\n--quiet --skip _on_rustc\n--quiet --test-threads=1\n")
            self.assertTrue((root / "target/tmp").is_dir())
            for commit in ({}, {"commit_sha": "b" * 40}):
                manifest.write_text(json.dumps(built | commit))
                with patch.object(ci, "ROOT", root), \
                        patch.object(ci, "head_commit", return_value="a" * 40), \
                        patch.dict(os.environ, WARPSPEC_PREBUILT_MANIFEST=str(manifest)), \
                        redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
                    ci.listed("check")
                self.assertIn(f"not {'a' * 40}", err.getvalue())
            manifest.write_text(json.dumps(built | {"commit_sha": "a" * 40}))
            with patch.object(ci, "ROOT", root), \
                    patch.object(ci, "head_commit", return_value="a" * 40), \
                    patch.dict(os.environ, WARPSPEC_PREBUILT_MANIFEST=str(manifest)), \
                    patch.object(ci, "cargo") as cargo_mock, \
                    patch.object(subprocess, "check_output", return_value="a: test\nb: test\n"):
                tb = ci.listed("check")
            cargo_mock.assert_not_called()
            self.assertEqual(tb.names, ["a", "b"])
            self.assertEqual(tb.executable, exe.resolve())
        with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE="ci-test"):
            self.assertEqual(ci.profile_args(), ["--profile", "ci-test"])
        with patch.dict(os.environ, WARPSPEC_CARGO_PROFILE=""):
            self.assertEqual(ci.profile_args(), [])


class RunAll(unittest.TestCase):
    """A prebuilt libtest binary passes only when every listed test runs and none are skipped"""

    def make_binary(self, directory: Path, listing: str, output: str, exit_code: int = 0) -> Path:
        exe = directory / "fake_suite"
        exe.write_text(
            "#!/bin/sh\n"
            'if [ "${1:-}" = "--list" ]; then\n'
            f"cat <<'EOF'\n{listing}EOF\n"
            "exit 0\n"
            "fi\n"
            f"cat <<'EOF'\n{output}EOF\n"
            f"exit {exit_code}\n"
        )
        exe.chmod(0o755)
        return exe

    def rejected(self, binary: str, extra: list[str], message: str) -> None:
        with redirect_stderr(io.StringIO()) as err, redirect_stdout(io.StringIO()), \
                self.assertRaises(SystemExit) as raised:
            ci.run_all(binary, extra)
        self.assertNotEqual(raised.exception.code, 0)
        self.assertIn(message, err.getvalue())

    def test_accepts_a_complete_run_and_rejects_missing_empty_skipped_or_short_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.rejected(str(root / "missing"), [], "is missing or not executable")

            good = self.make_binary(
                root,
                "a: test\nb: test\n",
                "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n",
            )
            with redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
                ci.run_all(str(good), ["--include-ignored"])

            empty = self.make_binary(root, "", "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n")
            self.rejected(str(empty), [], "no tests listed")

            ignored = self.make_binary(
                root,
                "a: test\nb: test\n",
                "test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out\n",
            )
            self.rejected(str(ignored), [], "1 ignored tests")

            filtered = self.make_binary(
                root,
                "a: test\nb: test\n",
                "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out\n",
            )
            self.rejected(str(filtered), [], "1 filtered out tests")

            zero_ran = self.make_binary(
                root,
                "a: test\nb: test\n",
                "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n",
            )
            self.rejected(str(zero_ran), [], "expected 2 tests to run, got 0")

            no_summary = self.make_binary(root, "a: test\n", "nothing here\n")
            self.rejected(str(no_summary), [], "printed 0 test summaries")

            failed = self.make_binary(
                root,
                "a: test\n",
                "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out\n",
                exit_code=101,
            )
            with redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()), \
                    self.assertRaises(SystemExit) as raised:
                ci.run_all(str(failed), [])
            self.assertEqual(raised.exception.code, 101)


class NightlyTlcChecks(unittest.TestCase):
    """fuzztla-nightly.yml builds and runs every TLC-backed xtask suite and formal/check-models.sh"""

    def setUp(self):
        self.workflows = {p.name: p.read_text() for p in (ci.ROOT / ".github/workflows").glob("*.yml")}
        self.nightly = self.workflows["fuzztla-nightly.yml"]
        self.caller = self.workflows["nightly-soundness.yml"]

    def rejected(self, message: str, **changed: str) -> None:
        workflows = self.workflows | {f"{k.replace('_', '-')}.yml": v for k, v in changed.items()}
        with redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit):
            ci.validate_tlc_checks(workflows)
        self.assertIn(message, err.getvalue())

    def test_validate_requires_the_job_its_build_and_both_checks(self):
        ci.validate_tlc_checks(self.workflows)

        # removing the new job fails validation
        without_job = re.sub(r"\n  tlc-checks:\n(?:    .*\n|\n| *#.*\n)*", "\n", self.nightly)
        self.rejected("runs trace_validate", fuzztla_nightly=without_job)

        # continue-on-error or conditional skipping at job or step level fails validation
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            "\n  tlc-checks:\n", "\n  tlc-checks:\n    continue-on-error: true\n"))
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            "\n  tlc-checks:\n", "\n  tlc-checks:\n    if: false\n"))
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            "      - name: Trace validation against TLC\n",
            "      - name: Trace validation against TLC\n        if: false\n"))
        self.rejected("runs formal/check-models.sh", fuzztla_nightly=self.nightly.replace(
            "      - name: Formal models against TLC\n",
            "      - name: Formal models against TLC\n        continue-on-error: true\n"))

        # dropping trace_validate, --include-ignored, run-all, or formal/check-models.sh fails
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            " -- --include-ignored", ""))
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            'python3 scripts/ci_tests.py run-all "$TRACE_VALIDATE_TOOLS/trace_validate" -- --include-ignored',
            '"$TRACE_VALIDATE_TOOLS/trace_validate" --include-ignored'))
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            'python3 scripts/ci_tests.py run-all "$TRACE_VALIDATE_TOOLS/trace_validate" -- --include-ignored',
            '# python3 scripts/ci_tests.py run-all "$TRACE_VALIDATE_TOOLS/trace_validate" -- --include-ignored'))
        self.rejected("runs formal/check-models.sh", fuzztla_nightly=self.nightly.replace(
            "formal/check-models.sh", "true"))
        self.rejected("runs formal/check-models.sh", fuzztla_nightly=self.nightly.replace(
            "formal/check-models.sh", "# formal/check-models.sh"))

        # dropping trace_validate from prepare's build or packaging fails
        self.rejected("build and package xtask suite trace_validate", fuzztla_nightly=self.nightly.replace(
            " --test trace_validate", ""))
        self.rejected("build and package xtask suite trace_validate", fuzztla_nightly=self.nightly.replace(
            "for suite in fuzz_diff trace_validate;", "for suite in fuzz_diff;"))

        # dropping needs: prepare fails
        self.rejected("runs trace_validate", fuzztla_nightly=self.nightly.replace(
            "\n  tlc-checks:\n    needs: prepare\n", "\n  tlc-checks:\n"))

        # dropping the nightly caller or making it ignore errors fails
        self.rejected("nightly-soundness.yml must run fuzztla-nightly.yml",
                      nightly_soundness=self.caller.replace(
                          "uses: ./.github/workflows/fuzztla-nightly.yml",
                          "uses: ./.github/workflows/other.yml"))
        self.rejected("nightly-soundness.yml must run fuzztla-nightly.yml",
                      nightly_soundness=self.caller.replace(
                          "\n  fuzz:\n", "\n  fuzz:\n    continue-on-error: true\n"))

    def test_tlc_checks_steps_fail_on_missing_tool_skipped_test_zero_tests_or_empty_models(self):
        job = ci.workflow_job(self.nightly, "tlc-checks")
        trace_step = job.split("- name: Trace validation against TLC\n", 1)[1].split("      - name:", 1)[0]
        trace_script = textwrap.dedent(trace_step.split("run: |\n", 1)[1])
        formal_step = job.split("- name: Formal models against TLC\n", 1)[1]
        formal_script = textwrap.dedent(formal_step.split("run: |\n", 1)[1])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            java_home = root / "jdk"
            (java_home / "bin").mkdir(parents=True)
            for tool in ("java", "javac"):
                (java_home / "bin" / tool).write_text("#!/bin/sh\nexit 0\n")
                (java_home / "bin" / tool).chmod(0o755)
            tools = root / "tools"
            tools.mkdir()
            (tools / "tla2tools.jar").write_text("jar")
            (root / "scripts").symlink_to(ci.ROOT / "scripts")
            base_env = os.environ | {
                "JAVA_HOME_21_X64": str(java_home),
                "TRACE_VALIDATE_TOOLS": str(tools),
                "TLA2TOOLS": str(tools / "tla2tools.jar"),
            }

            def write_tv(listing: str, output: str) -> None:
                exe = tools / "trace_validate"
                exe.write_text(
                    "#!/bin/sh\n"
                    'if [ "${1:-}" = "--list" ]; then\n'
                    f"cat <<'EOF'\n{listing}EOF\n"
                    "exit 0\n"
                    "fi\n"
                    f"cat <<'EOF'\n{output}EOF\n"
                    "exit 0\n"
                )
                exe.chmod(0o755)

            # passing baseline for the extracted trace_validate step
            write_tv("t1: test\n",
                     "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n")
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", trace_script],
                                 cwd=root, env=base_env, capture_output=True, text=True)
            self.assertEqual(res.returncode, 0, res.stderr)

            # missing java fails
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", trace_script],
                                 cwd=root, env=base_env | {"JAVA_HOME_21_X64": str(root / "no-jdk")},
                                 capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)

            # skipped (ignored) test fails
            write_tv("t1: test\nt2: test\n",
                     "test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out\n")
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", trace_script],
                                 cwd=root, env=base_env, capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("1 ignored tests", res.stderr)

            # zero tests run fails
            write_tv("",
                     "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n")
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", trace_script],
                                 cwd=root, env=base_env, capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("no tests listed", res.stderr)

            # empty model list in formal/receipts.tsv fails
            (root / "formal").mkdir()
            (root / "formal/check-models.sh").write_text((ci.ROOT / "formal/check-models.sh").read_text())
            (root / "formal/check-models.sh").chmod(0o755)
            (root / "formal/receipts.tsv").write_text("model\tcfg\tcode\tbroken\tgenerated\tdistinct\tdepth\n")
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", formal_script],
                                 cwd=root, env=base_env, capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("receipts.tsv lists no models", res.stderr)

            # missing tla2tools.jar fails formal step
            res = subprocess.run(["bash", "-euo", "pipefail", "-c", formal_script],
                                 cwd=root, env=base_env | {"TLA2TOOLS": str(root / "missing.jar")},
                                 capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)
