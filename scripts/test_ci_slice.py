import subprocess
import tempfile
import unittest
from pathlib import Path

import ci_slice
from ci_impact import Everything, Target, Unclaimed, Workspace
from ci_slice import Slice, Suite, Tests, join, read_edit, slice_of
from rust_items import Kind, SourceError, holds, items

SUITE = """\
#[path = "support/harness.rs"]
mod harness;

use std::fs as files;

const SPEC: &str = "tests/specs/One.tla";
const OTHER: &str = "tests/specs/Two.tla";
static UNUSED: u32 = 1;

struct Row {
    name: &'static str,
}

impl Row {
    fn show(&self) -> String {
        format!("{SPEC} {}", self.name) // a brace in a string: "}"
    }
}

macro_rules! written {
    ($name:ident, $value:expr) => {
        #[test]
        fn $name() {
            assert_eq!(made($value), 2);
        }
    };
}

written!(from_a_macro, 1);

fn made(n: u32) -> u32 {
    n + 1
}

fn count() -> u32 {
    1
}

fn helper() -> &'static str {
    r#"a raw " string { "#
}

fn read_both() -> usize {
    helper().len()
}

#[test]
fn direct() {
    assert_eq!(helper().len(), 18);
}

#[test]
fn through_another() {
    assert_eq!(read_both(), 18);
}

/// names the spec inside a string alone
#[test]
fn in_a_format_string() {
    assert!(files::exists(format!("{OTHER}")).unwrap());
}

#[cfg(target_os = "macos")]
mod apple {
    #[test]
    fn on_a_mac() {
        assert_eq!(super::both(), 2);
    }
}

#[test]
fn everywhere() {
    assert_eq!(both(), 2);
}

fn both() -> u32 {
    2
}

fn sometimes() -> u32 {
    3
}

#[test]
#[cfg_attr(debug_assertions, ignore = "slow in this build")]
fn in_some_builds() {
    assert_eq!(sometimes(), 3);
}

#[test]
#[ignore = "slow"]
fn ignored_one() {
    assert_eq!(Row { name: "x" }.show(), "");
}

mod inner {
    use super::count as total;

    #[test]
    fn under_another_name() {
        assert_eq!(total(), 1);
    }

    #[test]
    fn nested() {
        assert_eq!(super::SPEC.len(), 1);
    }
}
"""


class Repository(unittest.TestCase):
    """A small workspace with one commit, to edit"""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for path, text in {
            "Cargo.toml": '[package]\nname = "warpspec"\n[workspace]\nmembers = []\n',
            "src/main.rs": "fn main() {}\n",
            "README.md": "words\n",
            "tests/suite.rs": SUITE,
            "tests/plain.rs": '#[test]\nfn reads() {\n    run("tests/specs/Two.tla");\n}\n',
            "tests/lists.rs": '#[test]\nfn lists() {\n    read_dir("tests/specs");\n}\n'
                              '#[test]\nfn not_it() {\n    run("tests/specs");\n}\n'
                              '#[test]\nfn elsewhere() {\n    read_dir("tests/other");\n}\n',
            "tests/prefix.rs": '#[test]\nfn completes() {\n    run("tests/specs/Tw{end}.tla");\n}\n',
            "tests/odd.rs": '// Lonely is read by a program no test names\nmod empty {}\n'
                            '#[test]\nfn runs() {\n    run("tests/specs");\n}\n',
            "tests/common/util.rs": "pub fn shared() {}\n",
            "tests/specs/Lonely.tla": "---- MODULE Lonely ----\n====\n",
            "tests/support/harness.rs": "pub fn run() {}\n",
            "tests/specs/One.tla": "---- MODULE One ----\nEXTENDS Base\n====\n",
            "tests/specs/Two.tla": "---- MODULE Two ----\n====\n",
            "tests/specs/Base.tla": "---- MODULE Base ----\n====\n",
        }.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("init", "-q", "-b", "master")
        self.commit()

    def commit(self):
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "--no-gpg-sign", "-qm", "Add files")

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def sliced(self, *edits, system="linux"):
        """The slice after replacing some text in some files"""
        paths = []
        for path, old, new in edits:
            file = self.root / path
            text = file.read_text() if file.exists() else ""
            self.assertIn(old, text)
            file.parent.mkdir(exist_ok=True)
            file.write_text(text.replace(old, new, 1))
            paths.append(path)
        return slice_of(Workspace(self.root), {p: read_edit(self.root, "HEAD", p) for p in paths}, system)

    def exact(self, *edits, system="linux"):
        found = self.sliced(*edits, system=system)
        self.assertIsInstance(found, Slice)
        selected = {}
        for part in found.parts:
            self.assertIsInstance(part, Tests, part)
            selected[part.target.suite] = part.names
        return selected

    def whole(self, *edits):
        """Why the one suite an edit reaches runs whole"""
        found = self.sliced(*edits)
        self.assertIsInstance(found, Slice)
        [part] = [p for p in found.parts if p.target.suite == "suite"]
        self.assertIsInstance(part, Suite, part)
        return part.reason


class Selection(Repository):
    def test_an_edited_test_selects_itself(self):
        self.assertEqual(self.exact(("tests/suite.rs", "read_both(), 18", "read_both(), 19")),
                         {"suite": ("through_another",)})

    def test_a_nested_test_is_named_by_its_modules(self):
        self.assertEqual(self.exact(("tests/suite.rs", "SPEC.len(), 1", "SPEC.len(), 2")),
                         {"suite": ("inner::nested",)})

    def test_a_new_test_selects_itself(self):
        self.assertEqual(self.exact((
            "tests/suite.rs", "mod inner {", "/// says why\n#[test]\nfn added() {\n}\n\nmod inner {")),
            {"suite": ("added",)})

    def test_a_helper_selects_every_test_that_reaches_it(self):
        self.assertEqual(self.exact(("tests/suite.rs", "a raw", "b raw")),
                         {"suite": ("direct", "through_another")})

    def test_a_constant_is_followed_into_format_strings(self):
        self.assertEqual(self.exact(("tests/suite.rs", "specs/Two", "specs/One")),
                         {"suite": ("in_a_format_string",)})

    def test_a_helper_is_followed_through_a_renaming_use(self):
        self.assertEqual(self.exact(("tests/suite.rs", "    1\n}", "    2\n}")),
                         {"suite": ("inner::under_another_name",)})

    def test_edits_of_one_suite_join(self):
        self.assertEqual(
            self.exact(("tests/suite.rs", "a raw", "b raw"), ("tests/suite.rs", "len(), 1)", "len(), 2)")),
            {"suite": ("direct", "inner::nested", "through_another")})

    def test_a_spec_selects_the_tests_that_name_or_list_it(self):
        self.assertEqual(self.exact(("tests/specs/Two.tla", "====", "=====")),
                         {"suite": ("in_a_format_string",), "plain": ("reads",), "lists": ("lists",),
                          "prefix": ("completes",)})

    def test_a_spec_selects_the_readers_of_what_extends_it(self):
        found = self.sliced(("tests/specs/Base.tla", "====", "====="))
        self.assertIn(Target("warpspec", "suite"), {p.target for p in found.parts})

    def test_a_test_of_another_system_is_left_out(self):
        edit = ("tests/suite.rs", "    2\n", "    4\n")
        self.assertEqual(self.exact(edit, system="linux"), {"suite": ("everywhere",)})
        (self.root / "tests/suite.rs").write_text(SUITE)
        self.assertEqual(self.exact(edit, system="macos"),
                         {"suite": ("apple::on_a_mac", "everywhere")})

    def test_a_suite_of_another_system_has_no_slice_here(self):
        (self.root / "tests/mac.rs").write_text(
            '#![cfg(target_os = "macos")]\n#[test]\nfn on_a_mac() {}\n')
        self.commit()
        edit = ("tests/mac.rs", "on_a_mac() {}", "on_a_mac() { }")
        [part] = self.sliced(edit).parts
        self.assertEqual(part, Suite(Target("warpspec", "mac"),
                                     "no test that runs here reaches tests/mac.rs: on_a_mac"))
        edit = ("tests/mac.rs", "on_a_mac() { }", "on_a_mac() {  }")
        self.assertEqual(self.exact(edit, system="macos"), {"mac": ("on_a_mac",)})

    def test_a_suite_that_compiles_product_source_runs_whole_on_its_change(self):
        (self.root / "src/part.rs").write_text("pub fn part() {}\n")
        (self.root / "tests/inside.rs").write_text(
            '#[path = "../src/part.rs"]\nmod part;\n#[test]\nfn uses() {\n    part::part();\n}\n'
            "#[test]\nfn runs_the_command() {}\n")
        found = self.sliced(("src/part.rs", "{}", "{ }"))
        self.assertIn(Suite(Target("warpspec", "inside"), "src/part.rs is product source"), found.parts)

    def test_a_file_of_several_suites_gives_a_slice_of_each(self):
        (self.root / "tests/common/util.rs").write_text("pub fn shared() {}\n#[test]\nfn own() {}\n")
        for name in ("one", "two"):
            (self.root / f"tests/{name}.rs").write_text(
                f'#[path = "common/util.rs"]\nmod util;\n#[test]\nfn {name}() {{\n'
                "    util::shared();\n}\n")
        self.commit()
        self.assertEqual(self.exact(("tests/common/util.rs", "shared() {}", "shared() { }")),
                         {"one": ("one",), "two": ("two",)})
        self.assertEqual(self.exact(("tests/common/util.rs", "own() {}", "own() { }")),
                         {"one": ("one", "util::own"), "two": ("two", "util::own")})

    def test_documentation_selects_nothing(self):
        self.assertEqual(self.sliced(("README.md", "words", "more words")), Slice())


class Fallback(Repository):
    def test_what_cannot_be_placed_runs_the_suite_with_a_reason(self):
        for old, new, reason in [
            ("use std::fs as files;", "use std::fs as files; // x\nuse std::io;", "is in a use"),
            ("fn $name() {", "fn $name() { ", "is in a macro"),
            ("use std::fs as files;", "#![allow(dead_code)]\nuse std::fs as files;",
             "is outside every item"),
            ("written!(from_a_macro, 1)", "written!(from_a_macro, 2)", "is in a macro call"),
            ("self.name)", "self.name.len())", "is in a trait or impl"),
            ('"slow"', '"slower"', "is an attribute of ignored_one"),
            ("#[test]\nfn direct() {\n    assert_eq!(helper().len(), 18);\n}\n", "",
             "test direct was removed"),
            ("fn direct()", "fn renamed()", "test direct was removed"),
            ("n + 1", "n + 2", "reaches the change"),
            ("    3\n", "    5\n", "whether in_some_builds runs depends on the build"),
            ("static UNUSED: u32 = 1", "static UNUSED: u32 = 2", "no test that runs here reaches"),
            ("fn helper() ->", "fn helper( ->", "does not parse"),
            ("inside a string alone", "in a string", "changed only comments"),
            ('mod harness;', 'mod harness;\nmod missing;', "no source for mod missing"),
        ]:
            with self.subTest(old=old):
                before = (self.root / "tests/suite.rs").read_text()
                self.assertIn(reason, self.whole(("tests/suite.rs", old, new)))
                (self.root / "tests/suite.rs").write_text(before)

    def test_only_an_ignored_test_reaching_a_change_is_not_a_slice(self):
        self.assertIn("no test that runs", self.whole(("tests/suite.rs", 'name: "x"', 'name: "y"')))

    def test_shared_support_is_handed_over_and_an_unknown_path_stays_unexplained(self):
        found = self.sliced(("tests/support/harness.rs", "", "// x\n"), ("new-tool/main.go", "", "// x\n"),
                            ("README.md", "words", "more words"))
        self.assertEqual(found, Slice(handed=(Everything("tests/support/harness.rs"),),
                                      unclaimed=(Unclaimed("new-tool/main.go"),)))

    def test_a_path_that_reaches_every_job_keeps_the_tests_of_the_others(self):
        alone = self.sliced(("tests/suite.rs", "read_both(), 18", "read_both(), 19"))
        self.git("checkout", "-q", ".")
        both = self.sliced(("tests/suite.rs", "read_both(), 18", "read_both(), 19"),
                           ("tests/support/harness.rs", "", "// x\n"))
        self.assertTrue(alone.parts)
        self.assertEqual(both, Slice(alone.parts, (Everything("tests/support/harness.rs"),)))

    def test_shared_source_and_a_spec_no_test_names_run_their_suites(self):
        found = self.sliced(("tests/common/util.rs", "{}", "{ }"))
        self.assertEqual({p.reason for p in found.parts}, {"tests/common/util.rs is no module of tests/" + p.target.suite + ".rs"
                                                            for p in found.parts})
        self.assertEqual(len(found.parts), 5)
        found = self.sliced(("tests/specs/Lonely.tla", "====", "====="))
        self.assertIn("lists", {p.target.suite for p in found.parts})
        (self.root / "tests/lists.rs").write_text("")
        found = self.sliced(("tests/specs/Lonely.tla", "=====", "======"))
        self.assertEqual(found.parts, (Suite(Target("warpspec", "odd"),
                                             "no test names tests/specs/Lonely.tla"),))

    def test_a_product_source_runs_its_target_whole(self):
        found = self.sliced(("src/main.rs", "{}", "{ }"))
        self.assertEqual(found, Slice((Suite(Target("warpspec", None), "src/main.rs"),)))

    def test_a_suite_is_never_narrowed_and_an_empty_slice_cannot_be_made(self):
        target = Target("warpspec", "suite")
        narrow, wide = Tests(target, ("a",), "x"), Suite(target, "y")
        self.assertEqual(join([narrow, wide]), (wide,))
        self.assertEqual(join([wide, narrow]), (wide,))
        with self.assertRaises(ValueError):
            Tests(target, (), "x")


class Items(unittest.TestCase):
    def test_every_line_of_code_belongs_to_an_item(self):
        found = items("suite.rs", SUITE)
        self.assertEqual([i.name for i in found if i.kind is Kind.TEST],
                         ["direct", "through_another", "in_a_format_string", "on_a_mac", "everywhere",
                          "in_some_builds", "ignored_one", "under_another_name", "nested"])
        for number, line in enumerate(SUITE.splitlines(), 1):
            if line.strip():
                self.assertTrue(any(i.first <= number <= i.last for i in found), (number, line))

    def test_conditions_are_known_unknown_or_an_error(self):
        for condition, linux, windows in [
            ("unix", True, False), ("not(unix)", False, True), ('target_os = "linux"', True, False),
            ('any(windows, feature = "x")', None, True), ('all(unix, feature = "x")', None, False),
            ('not(all(target_os = "macos", feature = "metal"))', True, True),
            ("warpspec_repo_models", None, None), ("version(1)", None, None),
        ]:
            self.assertEqual((holds(condition, "linux"), holds(condition, "windows")),
                             (linux, windows), condition)
        for broken in ("", "all(unix", '= "x"'):
            with self.assertRaises(SourceError):
                holds(broken, "linux")

    def test_source_that_does_not_split_is_refused(self):
        for text in ("fn a() {", "fn a() { ] }", "fn a(] {}", "let x = 1;", '/* open', 'const A: &str = r#"open";',
                     "#[test]\n"):
            with self.subTest(text), self.assertRaises(SourceError):
                items("a.rs", text)

    def test_the_workspace_parses_and_its_tests_are_the_attributes_outside_macros(self):
        root = ci_slice.Path(__file__).resolve().parent.parent
        workspace = Workspace(root)
        for path, text in workspace.text.items():
            if "#[test]" not in text or "macro_rules!" in text or 'r"' in text or 'r#"' in text:
                continue
            found = sum(i.kind is Kind.TEST for i in items(path, text))
            written = sum(line.strip() == "#[test]" for line in text.splitlines())
            self.assertEqual(found, written, path)


if __name__ == "__main__":
    unittest.main()
