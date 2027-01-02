#!/usr/bin/env python3
"""Keep a cached target folder usable after a checkout

    ci_mtimes.py RECORD    run after the checkout and the restore, before the first build

Cargo rebuilds a crate when one of its files is newer than the crate's last build, and a checkout
makes every file new. This gives each path the time RECORD holds for the same git object, gives
every other path the present time, and writes RECORD for the next cache.

The time of a path is when its content first came in, not one old time for all. A cache grows over
many commits, and a crate that the last of them did not build still comes from an older one: it
must stay older than each file that changed since.

A folder counts as a path, by its tree, since build scripts watch folders. A path that git reports
as edited, untracked or ignored gets the present time, and so do the folders above it.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path, PurePosixPath

Record = dict[str, tuple[str, int]]


def git(root: Path, *args: str) -> list[str]:
    out = subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True).stdout
    return os.fsdecode(out).split("\0")[:-1]


def committed(root: Path) -> dict[str, str]:
    """The object of each file and folder of HEAD that the working tree still holds as committed"""
    objects = {}
    for line in git(root, "ls-tree", "-r", "-t", "-z", "HEAD"):
        meta, path = line.split("\t", 1)
        mode, _, name = meta.split(" ")
        # a link's own time decides nothing, and a submodule's folder is not ours
        if mode not in {"120000", "160000"}:
            objects[path] = name
    for line in git(root, "status", "--porcelain", "-z", "--ignored", "--no-renames"):
        path = PurePosixPath(line[3:])
        for own in (path, *path.parents):
            objects.pop(str(own), None)
    return objects


def read(record: Path) -> Record:
    """The paths of `record`, or none when there is no record, which makes every path new"""
    try:
        return {path: (str(name), int(at)) for path, (name, at) in json.loads(record.read_text()).items()}
    except FileNotFoundError:
        return {}


def keep(root: Path, record: Path, now: int) -> tuple[int, int]:
    """Sets the time of every path of HEAD, and returns how many kept theirs and how many are new"""
    known, kept = read(record), {}
    objects = committed(root)
    for path in git(root, "ls-tree", "-r", "-t", "-z", "--name-only", "HEAD"):
        target = root / path
        if target.is_symlink() or not target.exists():
            continue
        name = objects.get(path)
        old = known.get(path)
        at = old[1] if old and old[0] == name else now
        os.utime(target, ns=(at, at))
        if name:
            kept[path] = (name, at)
    record.parent.mkdir(parents=True, exist_ok=True)
    record.write_text(json.dumps(kept))
    old = sum(at != now for _, at in kept.values())
    return old, len(kept) - old


def main(argv: list[str]) -> None:
    if len(argv) != 1 or argv[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    old, new = keep(Path(__file__).resolve().parents[1], Path(argv[0]), time.time_ns())
    print(f"ci_mtimes: {old} paths are as in the cached build, {new} are new")


if __name__ == "__main__":
    main(sys.argv[1:])
