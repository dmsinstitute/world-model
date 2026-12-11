#!/usr/bin/env python3
"""Keep a fork of a world model up to date with its base (written by Claude).

A fork is a world model whose records are every record of its base plus its own. Its own records live in FORK/fork/
(hypotheses.jsonl, observations.jsonl, archived-ids.txt and definitions.jsonl, each optional), which the checker
ignores. sync rebuilds the fork's checked files as the base's current files followed by the fork's own, so every
addition to the base, and any record removed from it, reaches the fork. The rebuild is checked in a staging copy
and replaces the fork only if it passes, so a base that does not check never breaks the fork.

Usage:
    wmfs_fork.py sync FORK BASE

Standard library only. Exit status: 0 synced (or already up to date), 1 rejected, 2 could not run.
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

CHECKER = Path(__file__).resolve().parent / "wmfs.py"
JOINED = ("hypotheses.jsonl", "observations.jsonl", "archived-ids.txt")


def joined(base_file, own_file):
    """The base's lines, then the fork's own lines, with no line repeated (ids are content hashes)."""
    seen, lines = set(), []
    for path in (base_file, own_file):
        if path.is_file():
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip() and line not in seen:
                    seen.add(line)
                    lines.append(line)
    return "".join(line + "\n" for line in lines)


def build(fork, base, staging):
    """Write the rebuilt fork into staging: the fork's manifest, the base's definitions, then the joined files."""
    own = fork / "fork"
    shutil.copy2(fork / "wmfs.json", staging / "wmfs.json")
    shutil.copytree(base / "definitions", staging / "definitions")
    if (own / "definitions.jsonl").is_file():
        shutil.copy2(own / "definitions.jsonl", staging / "definitions" / "fork.jsonl")
    for name in JOINED:
        (staging / name).write_text(joined(base / name, own / name), encoding="utf-8")


def contents(folder):
    """Every file under folder, by relative path, so two definition folders can be compared."""
    if not folder.is_dir():
        return None
    return {str(p.relative_to(folder)): p.read_bytes() for p in folder.rglob("*") if p.is_file()}


def check(folder):
    result = subprocess.run([sys.executable, str(CHECKER), "check", str(folder)], capture_output=True, text=True)
    return result.returncode == 0, result.stdout + result.stderr


def sync(fork, base):
    ok, output = check(base)
    if not ok:
        print(f"the base does not check, so the fork was left as it was:\n{output}", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix=".sync-", dir=fork.parent) as temporary:
        staging = Path(temporary)
        build(fork, base, staging)
        ok, output = check(staging)
        if not ok:
            print(f"the rebuilt fork does not check, so the fork was left as it was:\n{output}", file=sys.stderr)
            return 1
        changed = False
        for name in JOINED:
            if (fork / name).read_bytes() != (staging / name).read_bytes():
                os.replace(staging / name, fork / name)
                changed = True
        if contents(fork / "definitions") != contents(staging / "definitions"):
            old = fork / "definitions.old"
            if (fork / "definitions").exists():
                os.replace(fork / "definitions", old)
            os.replace(staging / "definitions", fork / "definitions")
            shutil.rmtree(old, ignore_errors=True)
            changed = True
    print(f"synced {fork} with {base}" if changed else f"{fork} is already up to date with {base}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    syncing = commands.add_parser("sync", help="rebuild the fork as the base plus its own records")
    syncing.add_argument("fork")
    syncing.add_argument("base")
    args = parser.parse_args()
    fork, base = Path(args.fork).resolve(), Path(args.base).resolve()
    for folder in (fork, base):
        if not (folder / "wmfs.json").is_file():
            print(f"not a world model: {folder}", file=sys.stderr)
            return 2
    return sync(fork, base)


if __name__ == "__main__":
    sys.exit(main())
