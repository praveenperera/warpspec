"""The items of a Rust source and the lines each holds, read without a compiler

This splits a file at its braces after blanking comments and literals. It expands no macros and
resolves no names, so a caller must treat what it cannot place as reaching everything.
"""

from __future__ import annotations

import os
import re
from bisect import bisect_right
from collections.abc import Iterator
from dataclasses import dataclass
from enum import Enum
from pathlib import Path, PurePosixPath

OPAQUE = re.compile(
    r"""//[^\n]*|/\*|(?<!\w)[bc]?r(?P<hashes>\#*)"|[bc]?"(?:[^"\\]|\\.)*"|b?'(?:[^'\\\n]|\\(?:x..|u\{[^}]*\}|.))'""",
    re.S)
BLOCK_COMMENT = re.compile(r"/\*|\*/")
NOT_NEWLINE = re.compile(r"[^\n]")
ATTRIBUTE = re.compile(r"\s*#!?\[")
HEAD = re.compile(
    r"""\s*(?:pub(?:\s*\([^)]*\))?\s+)?(?:default\s+)?
    (?:(?P<macro>macro_rules)\s*!\s*(?P<macro_name>\w+)
      |(?:(?:const|async|unsafe|extern(?:\s*"\s*")?)\s+)*(?P<fn>fn)\s+(?P<fn_name>\w+)
      |(?P<value>const|static)\s+(?:mut\s+)?(?P<value_name>\w+)
      |(?P<type>struct|enum|union|type)\s+(?P<type_name>\w+)
      |(?:unsafe\s+)?(?P<trait>trait|impl)\b
      |(?P<mod>mod)\s+(?P<mod_name>\w+)
      |(?P<use>use|extern\s+crate)\b
      |(?:unsafe\s+)?(?P<foreign>extern)\b
      |(?P<call>[\w:]+)\s*!)""", re.X)
OPENING = re.compile(r"[{(\[;]")
BRACKET = re.compile(r"[{}()\[\]]")
CLOSING = {"}": "{", ")": "(", "]": "["}


class SourceError(ValueError):
    """The source does not split into items"""


class Kind(Enum):
    TEST = "test"
    FUNCTION = "function"
    VALUE = "constant"
    TYPE = "type"
    TRAIT = "trait or impl"
    MODULE = "module"
    USE = "use"
    MACRO = "macro"
    CALL = "macro call"
    FOREIGN = "extern block"


@dataclass(frozen=True)
class Item:
    kind: Kind
    name: str
    # the modules around it, from the root of its crate
    module: tuple[str, ...]
    path: str
    # the first and last line, attributes and doc comments included
    first: int
    last: int
    # the first line past the attributes, whose changes can turn the item on or off
    head: int
    text: str
    attributes: str
    # the module its file is, and the conditions under which it and what holds it are compiled
    root: tuple[str, ...] = ()
    conditions: tuple[str, ...] = ()

    @property
    def test_name(self) -> str:
        return "::".join((*self.module, self.name))

    def runs_on(self, system: str) -> bool | None:
        """Whether a plain test run on `system` runs this test, or None when that is unknown"""
        if re.search(r"#\[\s*ignore\b", self.attributes):
            return False
        found = [holds(condition, system) for condition in self.conditions]
        if False in found:
            return False
        return None if None in found or IGNORED_WHEN.search(self.attributes) else True


CONDITION = re.compile(r"#!?\[\s*cfg\s*\(")
IGNORED_WHEN = re.compile(r"#\[\s*cfg_attr\s*\((?=[^\]]*\bignore\b)")
PREDICATE = re.compile(r'\s*(\w+)\s*(?:(\()|=\s*"([^"]*)")?')


def conditions(attributes: str) -> tuple[str, ...]:
    code = masked(attributes)
    return tuple(attributes[found.end():closed(code, found.end() - 1) - 1]
                 for found in CONDITION.finditer(code))


def holds(condition: str, system: str) -> bool | None:
    """Whether a `cfg` condition is true in a test build on `system`, or None when unknown"""
    def read(at: int) -> tuple[bool | None, int]:
        found = PREDICATE.match(condition, at)
        if not found:
            raise SourceError(f"not a condition: {condition}")
        name, opens, value = found.groups()
        at = found.end()
        if not opens:
            known = {"test": True, "kani": False, "unix": system != "windows",
                     "windows": system == "windows"}
            return (value == system if name == "target_os" else known.get(name)), at
        inner = []
        while condition[at:].lstrip()[:1] != ")":
            result, at = read(at)
            inner.append(result)
            at += len(condition[at:]) - len(condition[at:].lstrip(" \n\t,"))
            if at >= len(condition):
                raise SourceError(f"not a condition: {condition}")
        at = condition.index(")", at) + 1
        match name:
            case "not":
                return (None if inner[0] is None else not inner[0]), at
            case "all":
                return (False if False in inner else None if None in inner else True), at
            case "any":
                return (True if True in inner else None if None in inner else False), at
        return None, at

    return read(0)[0]


def uncommented(text: str) -> str:
    """`text` with the same length and lines, its comments blank"""
    return masked(text, literals=False)


def masked(text: str, *, literals: bool = True) -> str:
    """`text` with the same length and lines, its comments and literals blank"""
    parts, at = [], 0
    while found := OPAQUE.search(text, at):
        parts.append(text[at:found.start()])
        end = found.end()
        if found[0] == "/*":
            depth = 1
            while depth:
                edge = BLOCK_COMMENT.search(text, end)
                if not edge:
                    raise SourceError("a block comment does not end")
                depth += 1 if edge[0] == "/*" else -1
                end = edge.end()
        elif found["hashes"] is not None:
            quote = '"' + found["hashes"]
            end = text.find(quote, end)
            if end < 0:
                raise SourceError("a raw string does not end")
            end += len(quote)
        opaque = text[found.start():end]
        comment = opaque.startswith(("//", "/*"))
        parts.append(NOT_NEWLINE.sub(" ", opaque) if literals or comment else opaque)
        at = end
    return "".join(parts) + text[at:]


def closed(code: str, at: int) -> int:
    """The end of the bracket that opens at `at`"""
    stack = []
    for found in BRACKET.finditer(code, at):
        if found[0] in CLOSING:
            if not stack or stack.pop() != CLOSING[found[0]]:
                raise SourceError("the brackets do not match")
            if not stack:
                return found.end()
        else:
            stack.append(found[0])
    raise SourceError("a bracket does not close")


def item_end(code: str, at: int, *, statement: bool) -> tuple[int, int | None]:
    """Where an item ends, and where its braces open"""
    while found := OPENING.search(code, at):
        if found[0] == ";":
            return found.end(), None
        end = closed(code, found.start())
        if found[0] == "{" and not statement:
            return end, found.start()
        at = end
    raise SourceError("an item does not end")


def items(path: str, text: str, module: tuple[str, ...] = (),
          outer: tuple[str, ...] = ()) -> list[Item]:
    """Every item of a source, those of its inline modules included, compiled under `outer`"""
    code = masked(text)
    starts = [0, *(m.end() for m in re.finditer("\n", text))]

    def line(offset: int) -> int:
        return bisect_right(starts, offset)

    root = module

    def walk(at: int, end: int, module: tuple[str, ...], outer: tuple[str, ...]) -> Iterator[Item]:
        while at < end:
            begin = at
            while attribute := ATTRIBUTE.match(code, at, end):
                at = closed(code, attribute.end() - 1)
                if "#!" in attribute[0]:
                    outer += conditions(text[begin:at])
                    begin = at
            if not code[at:end].strip():
                if code[begin:at].strip():
                    raise SourceError("an attribute without an item")
                return
            found = HEAD.match(code, at, end)
            if not found:
                snippet = code[at:end].strip().splitlines()[0][:60]
                raise SourceError(f"line {line(at + len(code[at:end]) - len(code[at:end].lstrip()))}: "
                                  f"not an item: {snippet}")
            head = at + len(code[at:end]) - len(code[at:end].lstrip())
            statement = bool(found["value"] or found["use"] or found["type"] == "type")
            stop, brace = item_end(code, found.end(), statement=statement)
            attributes = text[begin:at]
            name = next((n for n in (found["macro_name"], found["fn_name"], found["value_name"],
                                     found["type_name"], found["mod_name"], found["call"]) if n), "")
            if found["fn"]:
                kind = Kind.TEST if re.search(r"#\[\s*test\s*\]", code[begin:at]) else Kind.FUNCTION
            else:
                kind = next(k for group, k in (
                    ("macro", Kind.MACRO), ("value", Kind.VALUE), ("type", Kind.TYPE),
                    ("trait", Kind.TRAIT), ("mod", Kind.MODULE), ("use", Kind.USE),
                    ("foreign", Kind.FOREIGN), ("call", Kind.CALL)) if found[group])
            # comments above an item are its own
            first = line(begin)
            if begin and not text[begin:text.find("\n", begin) + 1].strip():
                first += 1
            inner = outer + conditions(attributes)
            yield Item(kind, name, module, path, first, line(stop - 1), line(head),
                       text[begin:stop], attributes, root, inner)
            if kind is Kind.MODULE and brace is not None:
                yield from walk(brace + 1, stop - 1, (*module, name), inner)
            at = stop

    return list(walk(0, len(code), module, outer))


def crate_items(root: Path, entry: str) -> list[Item]:
    """Every item of the crate whose root source is `entry`, through its module files"""
    found: list[Item] = []

    def load(path: str, module: tuple[str, ...], folder: PurePosixPath,
             outer: tuple[str, ...]) -> None:
        source = items(path, (root / path).read_text(), module, outer)
        found.extend(source)
        for item in source:
            if item.kind is not Kind.MODULE or not item.text.rstrip().endswith(";"):
                continue
            inner = item.module[len(module):]
            if given := re.search(r'#\[\s*path\s*=\s*"([^"]+)"', item.attributes):
                base = folder.joinpath(*inner) if inner else PurePosixPath(path).parent
                choices = [os.path.normpath(base / given[1])]
            else:
                base = folder.joinpath(*inner)
                choices = [str(base / f"{item.name}.rs"), str(base / item.name / "mod.rs")]
            file = next((c for c in choices if (root / c).is_file()), None)
            if file is None:
                raise SourceError(f"{path}: no source for mod {item.name}")
            where = PurePosixPath(file)
            owns = bool(given) or where.name == "mod.rs"
            load(file, (*item.module, item.name),
                 where.parent if owns else where.with_suffix(""), item.conditions)

    load(entry, (), PurePosixPath(entry).parent, ())
    return found
