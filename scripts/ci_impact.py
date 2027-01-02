"""What a changed path reaches, from the cargo manifests and the files the Rust sources name

A file in a package reaches that package's tests and, through the dependency graph, every
package built against it. A file outside every package, such as a spec or a recorded TLC log,
reaches the tests whose sources name it. `Workspace.claim` answers with one of

  Claim       the test targets to run whole, and the packages that only link the change
  Everything  it decides what runs or every suite is built with it, so the full plan runs
  Unclaimed   no rule explains the path, so the full plan runs
  Untested    no test on a pull request can fail because of it, with the reason
"""

from __future__ import annotations

import os
import re
import tomllib
from collections import defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import cache, cached_property
from pathlib import Path, PurePosixPath

from rust_items import SourceError, masked

CLI = "warpspec"
XTASK = "xtask"

# the action job in ci.yml: what it installs with, what it checks, and where it reads the version
ACTION = "action"
ACTION_INPUTS = ("Cargo.toml", "action.yml", "skills/warpspec/examples/")

# these decide what every job runs, how it builds, or what most suites accept
PLAN_INPUTS = (
    ".cargo/config.toml", ".github/workflows/ci.yml", "docs/schema/", "rust-toolchain.toml",
    "scripts/ci_impact.py", "scripts/ci_tests.py", "tests/support/",
)

# a path no test reads, by prefix or whole name, and why no pull request job needs to run for it
UNTESTED = {
    ".github/workflows/": "the workflow's own trigger runs it and preflight validates it",
    ".gitattributes": "release.yml packages with it",
    ".gitignore": "ignored files never reach a checkout",
    "LICENSE": "legal text, which package-check in quick-gate requires",
    "assets/": "images the README shows",
    "clippy.toml": "lint runs clippy on every pull request",
    "docs/": "documentation",
    "formal/": "models and receipts formal/check-models.sh checks nightly in fuzztla-nightly.yml",
    "justfile": "local commands",
    "results/": "recorded output of maintainer commands",
    "scripts/": "script-tests runs the script tests on every pull request",
    "specs/continuous/": "continuous-master.yml probes these models",
    "specs/sentinel/": "pr-fast-feedback.yml probes these models",
}

# the xtask job runs `gen models --check`, which reads the specs and models its catalog names
CHECKED_TOOLS = ("xtask/src/gen.rs", "xtask/src/gen/")

AUDIT_RULES = "xtask/src/audit.rs"
AUDIT_SOURCES = "tests/soundness_audit"

# these read a variable to choose the arguments of the tests a command starts; they compare nothing
PASSES_ON = {("xtask/src/verify/release_record.rs", "asks_for_rustc")}

SKIPPED_DIRS = {"target", "node_modules"}
LITERAL = re.compile(r'"((?:[^"\\\n]|\\.)*)"')
INCLUDE = re.compile(
    r'(?:\binclude(?:_str|_bytes)?!\s*[(\[{]|#\[path\s*=)\s*'
    r'(?:concat!\s*\(\s*env!\s*\(\s*"CARGO_MANIFEST_DIR"\s*\)\s*,\s*)?"([^"\n]+)"')
VISIBILITY = r"(?:pub(?:\([^)]*\))?\s+)?"
ITEM = re.compile(rf"^(?={VISIBILITY}(?:fn|struct|enum|trait|impl|const|static)\b)", re.M)
ITEM_NAME = re.compile(rf"{VISIBILITY}(?:(?:fn|struct|enum|trait|const|static)\s+(\w+)"
                       r"|impl(?:<[^>]*>)?\s+(?:[^{]*\bfor\s+)?(\w+))")
FUNCTION = re.compile(r"\bfn\s+(\w+)")
PLATFORM = re.compile(
    r"\bcfg(?:_attr)?!?\s*\([^\n]*\b(?:unix|windows|target_os|target_vendor|target_family)\b")


@dataclass(frozen=True)
class Target:
    """One test target: an integration suite, or the unit tests when `suite` is None"""

    package: str
    suite: str | None


@dataclass(frozen=True)
class Claim:
    whole: frozenset[Target]
    linked: frozenset[str]


@dataclass(frozen=True)
class Everything:
    path: str

    @property
    def reason(self) -> str:
        return f"{self.path} can change any job"


@dataclass(frozen=True)
class Unclaimed:
    path: str

    @property
    def reason(self) -> str:
        return f"nothing claims {self.path}"


@dataclass(frozen=True)
class Untested:
    reason: str


@dataclass(frozen=True)
class Dependency:
    name: str
    optional: bool
    # whether the edge turns on features of the dependency, which may pull in its optional ones
    features: bool


@dataclass(frozen=True)
class Package:
    name: str
    root: str
    links: tuple[Dependency, ...]
    dev: tuple[Dependency, ...]
    suites: frozenset[str]
    member: bool
    library: bool


def dependencies(tables: Iterable[dict], shared: dict) -> Iterator[Dependency]:
    for table in tables:
        for key, spec in table.items():
            spec = spec if isinstance(spec, dict) else {}
            base = shared.get(key, {}) if spec.get("workspace") else {}
            base = base if isinstance(base, dict) else {}
            defaults = spec.get("default-features", base.get("default-features", True))
            yield Dependency(spec.get("package", base.get("package", key)),
                             bool(spec.get("optional")),
                             bool(defaults or spec.get("features") or base.get("features")))


def read_package(root: Path, manifest: Path, workspace: dict) -> Package:
    data = tomllib.loads(manifest.read_text())
    shared = workspace.get("dependencies", {})
    scopes = [data, *data.get("target", {}).values()]
    home = manifest.parent.relative_to(root).as_posix()
    return Package(
        name=data["package"]["name"],
        root="" if home == "." else home + "/",
        links=tuple(dependencies((scope.get(section, {}) for scope in scopes
                                  for section in ("dependencies", "build-dependencies")), shared)),
        dev=tuple(dependencies((scope.get("dev-dependencies", {}) for scope in scopes), shared)),
        suites=frozenset(p.stem for p in (manifest.parent / "tests").glob("*.rs")),
        member=home == "." or home in workspace.get("members", []),
        library=(manifest.parent / "src/lib.rs").is_file())


@dataclass(frozen=True)
class Mention:
    reader: str
    # whether the compiler reads the file, rather than the program at run time
    included: bool


def test_source(path: str, text: str) -> str:
    """The part of a library or tool source that only its unit tests run"""
    if path.endswith("/tests.rs") or "/tests/" in path or "/test_support" in path:
        return text
    _, gate, tests = text.partition("#[cfg(test)]\n")
    return gate and tests


class Workspace:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.listings: dict[str, list[str]] = {}
        workspace = tomllib.loads((root / "Cargo.toml").read_text()).get("workspace", {})
        manifests = [root / "Cargo.toml", *sorted((root / "crates").glob("*/Cargo.toml")),
                     root / "xtask/Cargo.toml", root / "xtask/fetch-corpus/Cargo.toml"]
        packages = [read_package(root, m, workspace) for m in manifests if m.is_file()]
        self.packages = {p.name: p for p in packages}

    def owner(self, path: str) -> Package | None:
        """The package whose directory holds `path`; the root package owns only its own sources"""
        homes = [p for p in self.packages.values() if p.root and path.startswith(p.root)]
        if homes:
            return max(homes, key=lambda p: len(p.root))
        if path in {"Cargo.toml", "Cargo.lock", "build.rs"} or path.startswith(("src/", "tests/")):
            return self.packages.get(CLI)
        return None

    def built_from(self, name: str, *, features: bool = True, tests: bool = True) -> set[str]:
        """The workspace packages `name`'s own tests compile, itself included

        Without `tests`, those its library compiles, and without `features`, none of its optional ones.
        """
        start = self.packages[name]
        seen: set[tuple[str, bool]] = set()
        stack = [(name, features), *((d.name, d.features) for d in start.dev if tests)]
        while stack:
            key = stack.pop()
            if key in seen or key[0] not in self.packages:
                continue
            seen.add(key)
            stack += [(d.name, d.features) for d in self.packages[key[0]].links
                      if key[1] or not d.optional]
        return {package for package, _ in seen}

    @cached_property
    def dependents(self) -> dict[str, frozenset[str]]:
        """The packages whose tests compile each package, itself left out"""
        reached = defaultdict(set)
        for name in self.packages:
            for used in self.built_from(name) - {name}:
                reached[used].add(name)
        return {name: frozenset(reached[name]) for name in self.packages}

    def sources(self) -> Iterator[Path]:
        for top in ("build.rs", "src", "tests", "crates", "xtask"):
            if top.endswith(".rs"):
                yield from [self.root / top] if (self.root / top).is_file() else []
                continue
            for folder, names, files in os.walk(self.root / top):
                names[:] = [n for n in names if n not in SKIPPED_DIRS]
                yield from (Path(folder) / f for f in files if f.endswith(".rs"))

    @cached_property
    def text(self) -> dict[str, str]:
        return {p.relative_to(self.root).as_posix(): p.read_text() for p in self.sources()}

    @cached_property
    def test_modules(self) -> set[str]:
        """The sources a `#[cfg(test)] mod name;` declares"""
        found = set()
        for path, text in self.text.items():
            for name in re.findall(r"#\[cfg\(test\)\]\s*(?:pub(?:\([^)]*\))?\s+)?mod (\w+);", text):
                parent = PurePosixPath(path)
                if parent.stem not in {"lib", "main", "mod"}:
                    parent = parent.with_suffix("") / parent.name
                found |= {str(parent.parent / f"{name}.rs"), str(parent.parent / name / "mod.rs")}
        return found

    def run_time(self, reader: str) -> str:
        """The text of `reader` that runs in a test, where a path it names is one it reads"""
        owner = self.owner(reader)
        text = self.text[reader]
        inner = reader.removeprefix(owner.root) if owner else reader
        if not inner.startswith("src/") or reader in self.test_modules \
                or reader.startswith(CHECKED_TOOLS):
            return text
        return test_source(reader, text)

    def located(self, reader: str, name: str, included: bool) -> set[str]:
        """Where `name` points: beside the source for an include, else in its package or the root"""
        owner = self.owner(reader)
        beside = str(PurePosixPath(reader).parent)
        home = owner.root if owner and owner.root else "."
        paths = [os.path.normpath(f"{base}/{name}")
                 for base in ([beside, home] if included else [home, ".", beside])]
        paths = [p for p in paths if p != "." and not p.startswith("..")]
        present = [p for p in paths if self.present(p)]
        return {present[0]} if present else set(paths)

    def present(self, prefix: str) -> bool:
        folder, name = os.path.split(prefix)
        if folder not in self.listings:
            path = self.root / folder
            self.listings[folder] = os.listdir(path) if path.is_dir() else []
        return any(entry.startswith(name) for entry in self.listings[folder])

    @cached_property
    def mentions(self) -> tuple[dict[str, set[Mention]], dict[str, set[Mention]]]:
        """Readers by the path they name, and by a path prefix a format string completes"""
        exact: dict[str, set[Mention]] = defaultdict(set)
        prefixes: dict[str, set[Mention]] = defaultdict(set)
        for reader, text in self.text.items():
            literals = {(literal, False) for literal in LITERAL.findall(self.run_time(reader))}
            literals |= {(literal, True) for literal in INCLUDE.findall(text)}
            for literal, included in literals:
                named = re.sub(r"^(?:\{\w*\}/?)+", "", literal).lstrip("/")
                stem, brace, _ = named.partition("{")
                if "/" not in literal or not stem or re.search(r"[\s\\]", stem):
                    continue
                table = prefixes if brace and not stem.endswith("/") else exact
                for path in self.located(reader, stem, included):
                    table[path].add(Mention(reader, included))
        return exact, prefixes

    @cached_property
    def prefixes_by_folder(self) -> dict[str, list[tuple[str, set[Mention]]]]:
        folders = defaultdict(list)
        for prefix, found in self.mentions[1].items():
            folders[os.path.dirname(prefix)].append((prefix, found))
        return folders

    def readers(self, path: str) -> set[Mention]:
        """The Rust sources that name `path`, its name without the extension, or its directory

        A source that names only a directory reads the files it names elsewhere, or all those
        directly inside when it lists it.
        """
        exact, _ = self.mentions
        owner = self.owner(path)
        found = set(exact.get(path, ()))
        # cargo builds a package's own sources, so only an include makes another file read them
        if owner and path.endswith(".rs"):
            return {m for m in found if m.included and m.reader != path}
        found |= exact.get(os.path.splitext(path)[0], set())
        for prefix, mentioned in self.prefixes_by_folder.get(os.path.dirname(path), ()):
            if path.startswith(prefix):
                found |= mentioned
        where = PurePosixPath(path)
        home = {".", "tests", "crates", (owner.root if owner else "").rstrip("/")}
        for folder in map(str, where.parents):
            listed = folder == str(where.parent)
            found |= {m for m in exact.get(folder, ()) if folder not in home
                      and (where.stem in self.text[m.reader]
                           or listed and "read_dir" in self.text[m.reader])}
        if path.endswith(".md"):
            found = {m for m in found if m.included}
        return found

    @cache
    def specs_in(self, folder: str) -> dict[str, str]:
        return {p.relative_to(self.root).as_posix(): p.read_text(errors="replace")
                for p in (self.root / folder).glob("*.tla")}

    @cache
    def extending(self, path: str) -> frozenset[str]:
        """The specs beside `path` that load it, directly or through each other"""
        if not path.endswith(".tla"):
            return frozenset()
        found, stack = {path}, [path]
        texts = self.specs_in(os.path.dirname(path))
        while stack:
            stem = re.compile(rf"\b{re.escape(PurePosixPath(stack.pop()).stem)}\b")
            more = {p for p, text in texts.items() if p not in found and stem.search(text)}
            found |= more
            stack += more
        return frozenset(found - {path})

    def including(self, path: str) -> frozenset[Target]:
        """The suites that compile the source `path`, directly or through other shared sources"""
        found: set[Target] = set()
        seen, stack = {path}, [path]
        while stack:
            for reader in {m.reader for m in self.readers(stack.pop()) if m.included} - seen:
                seen.add(reader)
                owner = self.owner(reader)
                if owner and reader.startswith(owner.root + "tests/"):
                    found |= self.suites(owner, reader)
                stack.append(reader)
        return frozenset(found)

    def own_targets(self, package: Package) -> frozenset[Target]:
        return frozenset({Target(package.name, None),
                          *(Target(package.name, suite) for suite in package.suites)})

    def built_by(self, job: str) -> frozenset[Target]:
        """The targets the `cargo test --no-run` commands in a workflow job's text build"""
        found: set[Target] = set()
        for command in re.findall(r"^ +cargo test (.*--no-run.*)$", job, re.M):
            suites = re.findall(r"--test (\w+)", command)
            for name in re.findall(r"-p ([\w-]+)", command):
                found |= {Target(name, suite) for suite in suites} or self.own_targets(self.packages[name])
        return frozenset(found)

    def suites(self, package: Package, path: str) -> frozenset[Target]:
        """The suites a file under `package`'s tests belongs to; empty for a file they share"""
        inner = path.removeprefix(package.root + "tests/")
        stem = PurePosixPath(inner).parts[0].removesuffix(".rs")
        return frozenset({Target(package.name, stem)} if stem in package.suites else ())

    def read_by(self, mention: Mention) -> Claim:
        owner = self.owner(mention.reader)
        assert owner is not None
        in_tests = mention.reader.startswith(owner.root + "tests/")
        if in_tests:
            whole = self.suites(owner, mention.reader) or frozenset(
                Target(owner.name, suite) for suite in owner.suites)
            return Claim(whole, frozenset())
        if owner.name == CLI:
            return Claim(frozenset({Target(CLI, None)}), frozenset({CLI}))
        linked = self.dependents[owner.name] if mention.included else frozenset()
        return Claim(self.own_targets(owner), linked)

    @cache
    def gated_by(self, variable: str) -> frozenset[Target]:
        """The test targets that read an environment variable, directly or through tests/support

        Code that names the variable to set it for a command is not among them, nor is text that
        names shared code in a comment or a literal, nor a function in PASSES_ON.
        """
        constant = re.compile(rf'\b(?:const|static)\s+(\w+)\s*:[^=;]*=\s*"{re.escape(variable)}"')
        named = [rf'"{re.escape(variable)}"', *sorted(
            {rf"(?:\w+::)*{name}\b" for text in self.text.values() for name in constant.findall(text)})]
        read = re.compile(rf'\b(?:var|var_os|env!|option_env!)\s*\(\s*&?(?:{"|".join(named)})')
        shared = "tests/support/"
        items = defaultdict(str)
        for path, text in self.text.items():
            if path.startswith(shared):
                for item in ITEM.split(text):
                    if name := ITEM_NAME.match(item):
                        items[name[1] or name[2]] += item
        names = {name for name, item in items.items() if read.search(item)}
        while more := {name for name, item in items.items()
                       if name not in names and names & set(re.findall(r"\w+", item))}:
            names |= more

        def reads(path: str, text: str) -> bool:
            return any((path, ["", *FUNCTION.findall(text, 0, found.start())][-1]) not in PASSES_ON
                       for found in read.finditer(text))

        def uses(text: str) -> bool:
            if not names & set(re.findall(r"\w+", text)):
                return False
            try:
                return bool(names & set(re.findall(r"\w+", masked(text))))
            except SourceError:
                return True

        return frozenset(
            target for path, text in self.text.items() if not path.startswith(shared)
            and (reads(path, text) or uses(text))
            for target in self.read_by(Mention(path, False)).whole)

    @cached_property
    def audit_rules(self) -> tuple[str, ...]:
        """The path prefixes for which `cargo xtask select-audit` picks soundness modules"""
        source = (self.root / AUDIT_RULES).read_text()
        table = source.partition("const RULES: ")[2].partition("= &[")[2].partition("\n];")[0]
        return tuple(re.findall(r'\(\s*"([^"]+)",\s*(?:&\[|[A-Z_]+\b)', table))

    def audited(self, path: str) -> bool:
        """Whether select-audit can pick a module for `path`"""
        return not path.endswith(".md") and path.startswith(
            (AUDIT_SOURCES, *self.audit_rules))

    @cache
    def claim(self, path: str) -> Claim | Everything | Unclaimed | Untested:
        if path.startswith(PLAN_INPUTS):
            return Everything(path)
        # the workspace manifest and lockfile choose the versions and profiles of every package
        if path in {"Cargo.toml", "Cargo.lock"}:
            return Claim(frozenset({Target(CLI, None), Target(ACTION, None)}),
                         frozenset(self.packages))
        whole: set[Target] = {Target(ACTION, None)} if path.startswith(ACTION_INPUTS) else set()
        linked: set[str] = set()
        for mention in self.readers(path).union(*map(self.readers, self.extending(path))):
            claim = self.read_by(mention)
            whole |= claim.whole
            linked |= claim.linked
        owner = self.owner(path)
        if owner and not path.endswith(".md"):
            inner = path.removeprefix(owner.root)
            if inner.startswith("tests/"):
                whole |= self.suites(owner, path)
                if not any(target.package == owner.name for target in whole):
                    whole |= {Target(owner.name, suite) for suite in owner.suites}
            elif owner.name == CLI:
                whole.add(Target(CLI, None))
                linked.add(CLI)
            else:
                whole |= self.own_targets(owner)
                if not inner.startswith(("examples/", "benches/")):
                    linked |= self.dependents[owner.name]
        if whole or linked:
            return Claim(frozenset(whole), frozenset(linked))
        if path.endswith(".md"):
            return Untested("documentation")
        for prefix, reason in UNTESTED.items():
            if path == prefix or prefix.endswith("/") and path.startswith(prefix):
                return Untested(reason)
        for workflow, patterns in self.triggers.items():
            if any(matches(pattern, path) for pattern in patterns):
                return Untested(f"{workflow} runs on it")
        return Unclaimed(path)

    @cached_property
    def triggers(self) -> dict[str, list[str]]:
        """The path filters under which each other workflow runs on a pull request"""
        found = {}
        for workflow in sorted((self.root / ".github/workflows").glob("*.yml")):
            event = re.search(r"^  pull_request:\n((?:    .*\n|\n)*)", workflow.read_text(), re.M)
            filters = re.search(r"^    paths:[ ]*(.*)\n((?:      - .*\n)*)",
                                event[1] if event else "", re.M)
            if filters:
                listed = re.findall(r"^      - (.+)$", filters[2], re.M) \
                    or filters[1].strip("[]").split(",")
                found[workflow.name] = [p.strip().strip("'\"") for p in listed]
        return found

    def platform_specific(self, package: Package) -> bool:
        """Whether `package`'s sources choose code by operating system"""
        return any(PLATFORM.search(text) for path, text in self.text.items()
                   if path.startswith(package.root + "src/") and self.owner(path) == package)


def matches(pattern: str, path: str) -> bool:
    """GitHub's path filter syntax: `*` stays in one directory and `**` crosses them"""
    parts = re.split(r"(\*\*/?|\*)", pattern)
    return re.fullmatch("".join({"**/": "(?:.*/)?", "**": ".*", "*": "[^/]*"}.get(p, re.escape(p))
                                for p in parts), path) is not None
