"""The tests that workflows name, checked against the tests the sources hold

libtest passes a run whose filters match nothing, so a renamed or deleted test would leave its
step running nothing. This reads each `cargo test` command that takes exact names and each
`cargo miri test` command, and finds every name in the crate the command tests.
"""

from __future__ import annotations

import re
import shlex
import tomllib
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from rust_items import Kind, crate_items

COMMAND = re.compile(r"\bcargo(?:\s+\+\S+)?\s+(?P<miri>miri\s+)?test\b(?P<rest>[^\n]*)")
# the options after `--` that take a value in the next word
VALUED = {"--color", "--format", "--logfile", "--shuffle-seed", "--test-threads", "-Z"}


class BadName(ValueError):
    """A workflow names a test that does not exist, or one this cannot look for"""


@dataclass(frozen=True)
class Named:
    """The names one command gives libtest"""
    exact: bool
    filters: tuple[str, ...]
    skips: tuple[str, ...]


def named(arguments: list[str]) -> Named:
    exact, filters, skips = False, [], []
    words = iter(arguments)
    for word in words:
        if word == "--exact":
            exact = True
        elif word == "--skip":
            skips.append(next(words, ""))
        elif word.startswith("--skip="):
            skips.append(word.removeprefix("--skip="))
        elif word in VALUED:
            next(words, None)
        elif not word.startswith("-"):
            filters.append(word)
    return Named(exact, tuple(filters), tuple(skips))


def option(arguments: list[str], *names: str) -> list[str]:
    """Every value the command gives an option, as its next word or after `=`"""
    found = [arguments[at + 1] for at, word in enumerate(arguments[:-1]) if word in names]
    return found + [word.split("=", 1)[1] for word in arguments
                    if "=" in word and word.split("=", 1)[0] in names]


def package(root: Path, arguments: list[str]) -> Path:
    """The directory of the one package a command tests"""
    packages = option(arguments, "-p", "--package")
    if len(packages) > 1 or "--workspace" in arguments:
        raise BadName("names tests of more than one package")
    manifests = option(arguments, "--manifest-path")
    folder = (root / manifests[0]).parent if manifests else root
    if not packages:
        return folder
    for manifest in (root / "Cargo.toml", folder / "Cargo.toml", *sorted(root.glob("crates/*/Cargo.toml"))):
        if tomllib.loads(manifest.read_text()).get("package", {}).get("name") == packages[0]:
            return manifest.parent
    raise BadName(f"tests {packages[0]}, which is no package here")


def entries(root: Path, arguments: list[str]) -> tuple[str, ...]:
    """The root sources of the test binaries a command runs"""
    folder = package(root, arguments)
    chosen = [folder / "tests" / f"{name}.rs" for name in option(arguments, "--test")]
    everything = not chosen and not {"--lib", "--bins", "--tests"} & set(arguments)
    if everything or "--tests" in arguments:
        chosen += sorted((folder / "tests").glob("*.rs"))
    if everything or {"--lib", "--tests"} & set(arguments):
        chosen += [path for path in [folder / "src/lib.rs"] if path.is_file()]
    if everything or {"--bins", "--tests"} & set(arguments):
        chosen += [path for path in [folder / "src/main.rs"] if path.is_file()]
    for path in chosen:
        if not path.is_file():
            raise BadName(f"runs {path.relative_to(root)}, which does not exist")
    return tuple(str(path.relative_to(root)) for path in chosen)


@cache
def tests(root: Path, entry: str) -> frozenset[str]:
    return frozenset(item.test_name for item in crate_items(root, entry) if item.kind is Kind.TEST)


def check_command(root: Path, rest: str) -> None:
    words = shlex.split(rest, comments=True)
    split = words.index("--") if "--" in words else len(words)
    names = named(words[split + 1:])
    found = frozenset().union(*(tests(root, entry) for entry in entries(root, words[:split])))
    if names.exact and not names.filters:
        raise BadName("gives --exact and no name")
    for name in (*names.filters, *names.skips):
        if name not in found if names.exact else not any(name in test for test in found):
            raise BadName(f"names {name}, which is no test of that command")


def check(root: Path, workflows: dict[str, str]) -> list[str]:
    """What is wrong with the test names of each workflow, a line for each bad command"""
    wrong = []
    for file, source in workflows.items():
        # a command continues on the next line after a backslash
        for command in COMMAND.finditer(re.sub(r"\\\n\s*", " ", source)):
            if not command["miri"] and "--exact" not in command["rest"]:
                continue
            try:
                check_command(root, command["rest"])
            except ValueError as error:
                wrong.append(f"{file}: `{' '.join(command[0].split())[:120]}` {error}")
    return wrong
