"""The smallest set of tests a diff can fail that the sources can prove

Each changed line is placed in the Rust item that holds it. An edited test selects itself, and
an edited helper, constant or fixture every test that reaches its name. A change this cannot
place selects the whole suite and says why:

  Tests  exact tests of one suite
  Suite  every test of one target

A path that reaches every job is handed to the full plan. A path that no rule explains is kept
apart from it, since nothing then says which tests answer for it.
"""

from __future__ import annotations

import re
import subprocess
import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path

from ci_impact import LITERAL, Claim, Everything, Target, Unclaimed, Untested, Workspace
from rust_items import Item, Kind, SourceError, crate_items, items, uncommented

WORD = re.compile(r"\w+")
HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.M)
DIFF = ("diff", "-U0", "--no-renames", "--no-color", "--no-ext-diff")
# an edit to one of these can add, drop or rewire tests anywhere in its suite
UNBOUNDED = {Kind.MODULE, Kind.USE, Kind.MACRO, Kind.CALL, Kind.TRAIT, Kind.FOREIGN}
TEST_ATTRIBUTE = re.compile(r"#\[\s*test\s*\]")


@dataclass(frozen=True)
class Tests:
    target: Target
    names: tuple[str, ...]
    reason: str

    def __post_init__(self) -> None:
        if not self.names:
            raise ValueError("a slice of no tests")


@dataclass(frozen=True)
class Suite:
    target: Target
    reason: str


Part = Tests | Suite


@dataclass(frozen=True)
class Slice:
    """What a change reaches by name, and the paths that no list of tests bounds"""

    parts: tuple[Part, ...] = ()
    handed: tuple[Everything, ...] = ()
    unclaimed: tuple[Unclaimed, ...] = ()


@dataclass(frozen=True)
class Edit:
    """A file's text before the change and the lines it changed, on both sides"""

    before: str | None
    old: frozenset[int]
    new: frozenset[int]


def join(parts: Iterable[Part]) -> tuple[Part, ...]:
    """One part for each target, the widest asked for"""
    by_target: dict[Target, Part] = {}
    for part in parts:
        match by_target.get(part.target), part:
            case None, _:
                by_target[part.target] = part
            case Suite(), _:
                pass
            case Tests(), Suite():
                by_target[part.target] = part
            case Tests() as held, Tests():
                reasons = dict.fromkeys([*held.reason.split("; "), *part.reason.split("; ")])
                by_target[part.target] = Tests(
                    part.target, tuple(sorted({*held.names, *part.names})), "; ".join(reasons))
    return tuple(by_target[t] for t in sorted(by_target, key=lambda t: (t.package, t.suite or "")))


def read_edit(root: Path, base: str, path: str) -> Edit:
    """What `path` changed since the merge base, uncommitted edits included"""
    def git(*args: str) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(["git", *args], cwd=root, capture_output=True)

    start = subprocess.check_output(["git", "merge-base", base, "HEAD"], cwd=root, text=True).strip()
    shown = git("show", f"{start}:{path}")
    now = root / path
    if shown.returncode:
        lines = now.read_bytes().count(b"\n") + 1 if now.is_file() else 0
        return Edit(None, frozenset(), frozenset(range(1, lines + 1)))
    diff = subprocess.check_output(["git", *DIFF, start, "--", path], cwd=root)
    old, new = set(), set()
    for found in HUNK.finditer(diff.decode(errors="replace")):
        for lines, at, count in ((old, 1, 2), (new, 3, 4)):
            first, length = int(found[at]), int(found[count] or 1)
            lines |= set(range(first, first + length))
    return Edit(shown.stdout.decode(errors="replace"), frozenset(old), frozenset(new))


def names_a_file(text: str, stems: set[str]) -> bool:
    """Whether a source names one of `stems`, or starts its name and completes it at run time"""
    if any(stem in text for stem in stems):
        return True
    starts = {literal.partition("{")[0].rpartition("/")[2]
              for literal in LITERAL.findall(text) if "{" in literal}
    return any(stem.startswith(start) for start in starts if start for stem in stems)


def names_a_folder(text: str, folders: set[str]) -> bool:
    named = {literal.strip("/") for literal in LITERAL.findall(text)}
    return any(folder == name or folder.endswith("/" + name) for folder in folders
               for name in named if name)


class Unplaced(Exception):
    """Why a change cannot be bounded to some tests of its suite"""


class TestCrate:
    """The items of one test target, and which of its tests reach a name"""

    def __init__(self, root: Path, entry: str, test_macros: frozenset[str]) -> None:
        self.test_macros = test_macros
        try:
            self.items = crate_items(root, entry)
        except (SourceError, OSError) as error:
            raise Unplaced(f"{entry} does not parse: {error}") from error

    @cached_property
    def words(self) -> list[tuple[Item, frozenset[str]]]:
        return [(i, frozenset(WORD.findall(i.text))) for i in self.items if i.kind is not Kind.MODULE]

    @staticmethod
    def provides(item: Item) -> set[str]:
        """The names through which other items use this one"""
        if item.kind is Kind.USE:
            return set(re.findall(r"\bas\s+(\w+)", item.text))
        if item.kind in {Kind.TRAIT, Kind.FOREIGN}:
            head = item.text.removeprefix(item.attributes).partition("{")[0]
            return ({w for w in WORD.findall(head) if w[0].isupper()}
                    | set(re.findall(r"\b(?:fn|const|static|type)\s+(\w+)", item.text)))
        if item.kind is Kind.CALL:
            # the macro can define anything out of the words it is given
            return set(WORD.findall(item.text))
        return {item.name}

    def writes_tests(self, item: Item) -> bool:
        """Whether a macro names tests here that only the compiler sees"""
        return item.kind in {Kind.MACRO, Kind.CALL} and (
            item.name.rpartition("::")[2] in self.test_macros
            or TEST_ATTRIBUTE.search(item.text) is not None)

    def reaching(self, seeds: Iterable[Item]) -> set[Item]:
        """The tests that are in `seeds` or use one of them, directly or through other items"""
        reached = set()
        stack = list(seeds)
        while stack:
            item = stack.pop()
            if item in reached:
                continue
            reached.add(item)
            if self.writes_tests(item):
                raise Unplaced(f"{item.path}:{item.first} {item.kind.value} {item.name} reaches the change")
            if item.kind is Kind.TEST:
                continue
            names = self.provides(item)
            stack += [other for other, words in self.words
                      if other not in reached and names & words]
        return {i for i in reached if i.kind is Kind.TEST}


def innermost(found: list[Item], line: int) -> Item | None:
    holding = [i for i in found if i.first <= line <= i.last]
    return min(holding, key=lambda i: i.last - i.first, default=None)


def key(item: Item) -> tuple[object, ...]:
    return item.kind, item.module, item.name


def changed_items(path: str, module: tuple[str, ...], edit: Edit, text: str) -> list[Item]:
    """The items `edit` changed, as they are now"""
    try:
        now = items(path, text, module)
        was = items(path, edit.before, module) if edit.before is not None else []
    except SourceError as error:
        raise Unplaced(f"{path} does not parse: {error}") from error
    found: dict[Item, None] = {}
    for source, side, lines in (("after", now, edit.new), ("before", was, edit.old)):
        whole = text if source == "after" else edit.before or ""
        code = uncommented(whole).split("\n")
        other = {key(i): i for i in (was if source == "after" else now)}
        for line in sorted(lines):
            if line > len(code) or not code[line - 1].strip():
                continue
            item = innermost(side, line)
            where = f"{path}:{line}"
            if item is None:
                raise Unplaced(f"{where} is outside every item")
            added = key(item) not in other
            if item.kind in UNBOUNDED:
                raise Unplaced(f"{where} is in a {item.kind.value}")
            if source == "before" and added:
                raise Unplaced(f"{item.kind.value} {item.name} was removed from {path}")
            plain = item.kind is Kind.TEST and added \
                and re.sub(r"\s", "", uncommented(item.attributes)) == "#[test]"
            if line < item.head and not plain:
                raise Unplaced(f"{where} is an attribute of {item.name}")
            found[item if source == "after" else other[key(item)]] = None
    return list(found)


class Slicer:
    def __init__(self, workspace: Workspace, edits: Mapping[str, Edit], system: str) -> None:
        self.system = system
        self.workspace = workspace
        self.edits = edits
        self.crates: dict[str, TestCrate] = {}

    @cached_property
    def test_macros(self) -> frozenset[str]:
        """The macros anywhere in the workspace that write a test"""
        found: set[str] = set()
        for path, text in self.workspace.text.items():
            if "macro_rules!" not in text or not TEST_ATTRIBUTE.search(text):
                continue
            try:
                found |= {item.name for item in items(path, text)
                          if item.kind is Kind.MACRO and TEST_ATTRIBUTE.search(item.text)}
            except SourceError:
                found |= set(re.findall(r"macro_rules!\s*(\w+)", text))
        return frozenset(found)

    def crate(self, entry: str) -> TestCrate:
        if entry not in self.crates:
            self.crates[entry] = TestCrate(self.workspace.root, entry, self.test_macros)
        return self.crates[entry]

    def named(self, target: Target, found: set[Item], reason: str) -> Tests:
        runs = {i: i.runs_on(self.system) for i in found}
        if unknown := min((i.test_name for i, known in runs.items() if known is None), default=None):
            raise Unplaced(f"whether {unknown} runs depends on the build")
        names = tuple(sorted(i.test_name for i, known in runs.items() if known))
        if not names:
            raise Unplaced(f"no test that runs here reaches {reason}")
        return Tests(target, names, reason)

    def edited(self, target: Target, entry: str, path: str) -> Tests:
        """The tests of `target` that an edit to its own source reaches"""
        now = self.workspace.root / path
        if not now.is_file():
            raise Unplaced(f"{path} was removed")
        crate = self.crate(entry)
        # a suite can compile one file as several modules
        roots = {i.root for i in crate.items if i.path == path}
        if not roots:
            raise Unplaced(f"{path} is no module of {entry}")
        text = now.read_text()
        changed = [item for root in sorted(roots)
                   for item in changed_items(path, root, self.edits[path], text)]
        if not changed:
            raise Unplaced(f"{path} changed only comments or blank lines")
        placed = {(key(i), i.path) for i in changed}
        seeds = [i for i in crate.items if (key(i), i.path) in placed]
        if len({(key(i), i.path) for i in seeds}) != len(placed):
            raise Unplaced(f"{path} holds items its suite does not")
        labels = [i.test_name if i.kind is Kind.TEST else f"{i.kind.value} {i.name}" for i in changed]
        shown = ", ".join(labels[:3]) + (f" and {len(labels) - 3} more" if len(labels) > 3 else "")
        return self.named(target, crate.reaching(seeds), f"{path}: {shown}")

    def reading(self, target: Target, entry: str, path: str) -> Tests | None:
        """The tests of `target` that name the file `path`, or list a folder above it

        None when no test does either, since then the suite cannot read it.
        """
        crate = self.crate(entry)
        sources = [i for i in crate.items if i.kind is not Kind.MODULE]
        stems = {Path(p).stem for p in (path, *self.workspace.extending(path))}
        found = crate.reaching(i for i in sources if names_a_file(i.text, stems))
        folders = {str(parent) for parent in Path(path).parents} - {"."}
        found |= (crate.reaching(i for i in sources if "read_dir" in i.text)
                  & crate.reaching(i for i in sources if names_a_folder(i.text, folders)))
        if not found:
            return None
        return self.named(target, found, path)

    def part(self, target: Target, path: str) -> Part | None:
        package = self.workspace.packages.get(target.package)
        if package is None or target.suite is None:
            return Suite(target, path)
        entry = f"{package.root}tests/{target.suite}.rs"
        try:
            if path.endswith(".rs"):
                # a suite that compiles product source also runs the product
                if "tests" not in Path(path).parts:
                    raise Unplaced(f"{path} is product source")
                return self.edited(target, entry, path)
            if path.endswith("Cargo.toml"):
                raise Unplaced(f"{path} can change any test")
            return self.reading(target, entry, path)
        except Unplaced as error:
            return Suite(target, str(error))

    def slice(self) -> Slice:
        parts: list[Part] = []
        handed: list[Everything] = []
        unclaimed: list[Unclaimed] = []
        for path in sorted(self.edits):
            match self.workspace.claim(path):
                case Everything() as found:
                    handed.append(found)
                case Unclaimed() as found:
                    unclaimed.append(found)
                case Untested():
                    pass
                case Claim() as claim:
                    placed = [part for target in claim.whole if (part := self.part(target, path))]
                    if claim.whole and not placed:
                        placed = [Suite(target, f"no test names {path}") for target in claim.whole]
                    parts += placed
        return Slice(join(parts), tuple(handed), tuple(unclaimed))


def this_system() -> str:
    """The name `target_os` gives the system this runs on"""
    return {"darwin": "macos", "win32": "windows"}.get(sys.platform, sys.platform)


def slice_of(workspace: Workspace, edits: Mapping[str, Edit],
             system: str | None = None) -> Slice:
    """What `edits` reach among the tests that run on `system`, which is this one by default"""
    return Slicer(workspace, edits, system or this_system()).slice()
