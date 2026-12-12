#!/usr/bin/env python3
"""Check tracked files, commit messages, and text for internal planning or review IDs

Usage:
  check_internal_ids.py                               scan tracked text files
  check_internal_ids.py --self-test                   run built-in pattern tests
  check_internal_ids.py --commit-range BASE..HEAD     scan commit messages in range
  check_internal_ids.py --check-commits BASE HEAD     scan commit messages in BASE..HEAD
  check_internal_ids.py --check-env LABEL VAR         scan text from environment variable VAR
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SCAN_EXTENSIONS = frozenset(
    {
        ".rs",
        ".md",
        ".toml",
        ".yml",
        ".yaml",
        ".sh",
        ".ps1",
        ".py",
        ".js",
        ".ts",
        ".json",
    }
)

EXCLUDE_PREFIXES = (
    "corpus/",
    "third_party/",
    "tools/",
    "model/gen/",
    "results/",
)

EXCLUDE_FILES = frozenset(
    {
        "Cargo.lock",
        "scripts/check_internal_ids.py",
    }
)

# Patterns checked against tracked files. Require whitespace or start-of-line before
# parenthesized short tags so TLA+ actions like `RMPrepare(r1)` and Rust `Some(r1)` stay clean
FILE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("wave", re.compile(r"\bWave\s+[0-9]+[A-Za-z0-9-]*\b")),
    ("track", re.compile(r"\bTrack\s+[0-9]+[A-Za-z0-9-]*\b")),
    ("gate", re.compile(r"\bGate\s+[0-9]+[A-Za-z0-9-]*\b")),
    ("pr-round", re.compile(r"\bPR\s+#[0-9]+\s+r[0-9]+\b")),
    ("priority-item", re.compile(r"\bP[0-2]-[0-9]+\b")),
    (
        "paren-tag",
        re.compile(r"(?:^|\s)\((?:r[0-9]+|W[0-9]+[A-Za-z0-9-]*|M[0-9]+[A-Za-z0-9-]*)\)"),
    ),
    ("roadmap-doc", re.compile(r"\bv0[0-9]-(?:roadmap|TASKS)\b")),
)

# Commit messages and PR metadata also reject numbered Phase tags
COMMIT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = FILE_PATTERNS + (
    ("phase", re.compile(r"\bPhase\s+[0-9]+[A-Za-z0-9-]*\b")),
)


def scan_text(
    text: str, patterns: tuple[tuple[str, re.Pattern[str]], ...]
) -> list[tuple[int, str, str, str]]:
    """Return `(line_no, rule, match, line_text)` hits for `text`"""
    hits: list[tuple[int, str, str, str]] = []
    for lineno, line in enumerate(text.splitlines(), 1):
        for rule, pat in patterns:
            for m in pat.finditer(line):
                hits.append((lineno, rule, m.group(0).strip(), line.strip()))
    return hits


def should_scan_path(rel_path: str) -> bool:
    if rel_path in EXCLUDE_FILES or rel_path.startswith(EXCLUDE_PREFIXES):
        return False
    return Path(rel_path).suffix in SCAN_EXTENSIONS


def scan_tracked_files(include_untracked: bool = False) -> list[str]:
    cmds = [["git", "-C", str(ROOT), "ls-files", "-z"]]
    if include_untracked:
        cmds.append(
            ["git", "-C", str(ROOT), "ls-files", "-z", "--others", "--exclude-standard"]
        )
    seen: set[str] = set()
    violations: list[str] = []
    for cmd in cmds:
        proc = subprocess.run(cmd, check=True, capture_output=True)
        for raw in proc.stdout.split(b"\0"):
            if not raw:
                continue
            rel = raw.decode("utf-8", errors="surrogateescape")
            if rel in seen or not should_scan_path(rel):
                continue
            seen.add(rel)
            full = ROOT / rel
            if full.is_symlink() or not full.is_file():
                continue
            text = full.read_text(encoding="utf-8", errors="replace")
            for lineno, rule, token, line in scan_text(text, FILE_PATTERNS):
                violations.append(f"{rel}:{lineno}: [{rule}] {token!r} :: {line}")
    return violations


def scan_commit_range(rev_range: str) -> list[str]:
    proc = subprocess.run(
        ["git", "-C", str(ROOT), "log", "--format=%H%x1f%B%x1e", rev_range],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        err = proc.stderr.strip() or f"git log failed for {rev_range}"
        raise RuntimeError(err)
    violations: list[str] = []
    for record in proc.stdout.split("\x1e"):
        record = record.strip("\n")
        if not record:
            continue
        sha, sep, body = record.partition("\x1f")
        if not sep:
            continue
        short = sha[:12]
        for lineno, rule, token, line in scan_text(body, COMMIT_PATTERNS):
            violations.append(f"commit {short}:{lineno}: [{rule}] {token!r} :: {line}")
    return violations


def run_self_test() -> None:
    file_positives = [
        ("(Wave 3C-1)", {"wave"}),
        ("Track 2F", {"track"}),
        ("Gate 6", {"gate"}),
        ("PR #149 r7 P0", {"pr-round"}),
        ("P0-1 (r5)", {"priority-item", "paren-tag"}),
        ("P1-2: check order", {"priority-item"}),
        ("(r9): fixed table", {"paren-tag"}),
        ("see (W3C-1) and (M2)", {"paren-tag"}),
        ("v02-roadmap and v03-TASKS", {"roadmap-doc"}),
    ]
    for sample, expected_rules in file_positives:
        found = {rule for _, rule, _, _ in scan_text(sample, FILE_PATTERNS)}
        assert expected_rules <= found, (
            f"expected {expected_rules} for file sample {sample!r}, got {found}"
        )

    commit_positives = [
        ("Fix bug (Phase 1)", {"phase"}),
        ("Re-land Gate 6 soundness fixes", {"gate"}),
        ("Complete Wave 3C-1 cleanup", {"wave"}),
        ("Land Track 2F runner", {"track"}),
        ("Address PR #149 r7 feedback", {"pr-round"}),
        ("Fix P0-1 (r5) init ordering", {"priority-item", "paren-tag"}),
    ]
    for sample, expected_rules in commit_positives:
        found = {rule for _, rule, _, _ in scan_text(sample, COMMIT_PATTERNS)}
        assert expected_rules <= found, (
            f"expected {expected_rules} for commit sample {sample!r}, got {found}"
        )

    file_negatives = [
        "RMPrepare(r1)",
        "Some(r1)",
        "Ok(W1)",
        "Pair(M2)",
        "Phase 1a",
        "Phase 2b",
        "Waves Per SM",
        "Bump(P1) and MODULE P2",
        "Wave <N>, Track <N>, Gate <N>, PR #<N> r<N>, P0-<N>, (r<N>), v0<N>-roadmap",
    ]
    for sample in file_negatives:
        found = scan_text(sample, FILE_PATTERNS)
        assert not found, f"false positive for file sample {sample!r}: {found}"

    commit_negatives = [
        "Fix counterexample trace for RMPrepare(r1)",
        "Keep Some(r1) handling and Waves Per SM metric",
        "Strip internal planning and review IDs from comments",
    ]
    for sample in commit_negatives:
        found = scan_text(sample, COMMIT_PATTERNS)
        assert not found, f"false positive for commit sample {sample!r}: {found}"

    assert not should_scan_path("corpus/examples/Paxos.tla")
    assert not should_scan_path("third_party/CommunityModules/Foo.rs")
    assert not should_scan_path("tools/tlapm-src/foo.py")
    assert not should_scan_path("model/gen/foo.rs")
    assert not should_scan_path("results/run.json")
    assert not should_scan_path("Cargo.lock")
    assert not should_scan_path("scripts/check_internal_ids.py")
    assert should_scan_path("src/main.rs")
    assert should_scan_path("AGENTS.md")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Reject internal planning and review IDs in tracked files and commits."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="run built-in positive and negative pattern tests",
    )
    parser.add_argument(
        "--files",
        action="store_true",
        help="scan tracked text files (default when no other check flag is passed)",
    )
    parser.add_argument(
        "--include-untracked",
        action="store_true",
        help="also scan non-ignored untracked text files when scanning files",
    )
    parser.add_argument(
        "--commit-range",
        metavar="RANGE",
        help="scan commit messages in git revision range (e.g. origin/master..HEAD)",
    )
    parser.add_argument(
        "--check-commits",
        nargs=2,
        metavar=("BASE", "HEAD"),
        help="scan commit messages in BASE..HEAD",
    )
    parser.add_argument(
        "--check-env",
        nargs=2,
        action="append",
        default=[],
        metavar=("LABEL", "VAR"),
        help="scan text stored in environment variable VAR with commit rules",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        run_self_test()
        print("check_internal_ids: self-test passed")
        if not (args.files or args.commit_range or args.check_commits or args.check_env):
            return 0

    explicit_mode = bool(args.files or args.commit_range or args.check_commits or args.check_env)
    violations: list[str] = []

    if args.files or not explicit_mode:
        violations.extend(scan_tracked_files(include_untracked=args.include_untracked))

    if args.commit_range:
        try:
            violations.extend(scan_commit_range(args.commit_range))
        except RuntimeError as exc:
            print(f"check_internal_ids: {exc}", file=sys.stderr)
            return 2

    if args.check_commits:
        base, head = args.check_commits
        try:
            violations.extend(scan_commit_range(f"{base}..{head}"))
        except RuntimeError as exc:
            print(f"check_internal_ids: {exc}", file=sys.stderr)
            return 2

    for label, var in args.check_env:
        value = os.environ.get(var, "")
        for lineno, rule, token, line in scan_text(value, COMMIT_PATTERNS):
            violations.append(f"{label}:{lineno}: [{rule}] {token!r} :: {line}")

    if violations:
        print(
            "Internal planning or review IDs found (describe the behavior or invariant directly):",
            file=sys.stderr,
        )
        for v in violations:
            print(f"  {v}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
