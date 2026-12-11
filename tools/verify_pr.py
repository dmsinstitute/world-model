#!/usr/bin/env python3
"""Verify a world-model PR or local contribution batch (append-only, FEL proofs, computed evidence, metrics delta).

Usage:
    verify_pr.py FOLDER [--base BASE_FOLDER] [--git-base REF] [--strict-no-new-informal] [--json]

Exit codes:
    0  accepted
    1  rejected (WMFS/FEL/history/policy failure)
    2  usage or environment error
"""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from wmfs import Checker
from wmfs_desk import build_desk, compute_metrics


def checkout_git_base(folder, ref, dest):
    """Export folder at git ref into dest for append-only comparison."""
    folder = Path(folder).resolve()
    top = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        cwd=folder, capture_output=True, text=True,
    )
    if top.returncode != 0:
        return None
    repo_root = Path(top.stdout.strip())
    rel = folder.relative_to(repo_root).as_posix()
    ls = subprocess.run(
        ["git", "ls-tree", "-r", "--name-only", ref, rel],
        cwd=repo_root, capture_output=True, text=True,
    )
    if ls.returncode != 0 or not ls.stdout.strip():
        return None
    base_dir = Path(dest) / folder.name
    for file_rel in ls.stdout.splitlines():
        sub = Path(file_rel).relative_to(rel)
        out = base_dir / sub
        out.parent.mkdir(parents=True, exist_ok=True)
        blob = subprocess.run(["git", "show", f"{ref}:{file_rel}"], cwd=repo_root, capture_output=True)
        if blob.returncode != 0:
            return None
        out.write_bytes(blob.stdout)
    return base_dir


def verify(folder, base=None, git_base=None, strict_no_new_informal=False):
    folder = Path(folder)
    if not folder.is_dir():
        return {"accepted": False, "errors": [{"code": "E_PATH", "where": str(folder), "message": "not a folder"}]}, 2

    tmp = None
    try:
        base_dir = Path(base) if base else None
        if base_dir is None and git_base:
            tmp = tempfile.mkdtemp(prefix="wmfs-base-")
            base_dir = checkout_git_base(folder, git_base, tmp)

        checker = Checker(folder, previous=base_dir)
        report = checker.run()
        if report is None:
            return {"accepted": False, "errors": checker.errors, "report": None}, 1

        after_metrics = compute_metrics(checker, report=report)
        after_desk = build_desk(checker, report=report)
        delta = None
        new_records = []
        policy_errors = []

        if base_dir is not None and base_dir.is_dir():
            base_checker = Checker(base_dir)
            base_report = base_checker.run()
            base_metrics = compute_metrics(base_checker, report=base_report) if base_report else None
            base_desk = build_desk(base_checker, report=base_report) if base_report else None
            base_ids = set(base_checker.records)
            new_records = [r for rid, r in checker.records.items() if rid not in base_ids]
            if strict_no_new_informal:
                for r in new_records:
                    if r["kind"] in ("definition", "hypothesis") and r["form"] != "fel":
                        if not (r["kind"] == "hypothesis" and r["evidence"] is not None):
                            policy_errors.append({
                                "code": "E_POLICY",
                                "where": r["id"],
                                "message": "new definition/hypothesis must be in FEL under --strict-no-new-informal",
                            })
            if base_metrics and after_metrics:
                base_pts = {l["author"]: l.get("points", 0) for l in base_metrics.get("leaderboard", ())}
                after_pts = {l["author"]: l.get("points", 0) for l in after_metrics.get("leaderboard", ())}
                pts_by_author = {
                    a: after_pts[a] - base_pts.get(a, 0)
                    for a in sorted(after_pts)
                    if after_pts[a] != base_pts.get(a, 0)
                }
                delta = {
                    "new_records": len(new_records),
                    "verified_claims": after_metrics["totals"]["verified_claims"] - base_metrics["totals"]["verified_claims"],
                    "fel_claims": after_metrics["totals"]["fel_claims"] - base_metrics["totals"]["fel_claims"],
                    "predictions_scored": after_metrics["totals"]["predictions_scored"] - base_metrics["totals"]["predictions_scored"],
                    "open_tasks": after_desk["total_tasks"] - base_desk["total_tasks"],
                    "points_earned": sum(pts_by_author.values()),
                    "points_by_author": pts_by_author,
                }

        if policy_errors:
            return {"accepted": False, "errors": policy_errors, "report": report, "delta": delta}, 1

        return {
            "accepted": True,
            "errors": [],
            "report": report,
            "metrics": after_metrics,
            "open_tasks": after_desk["total_tasks"],
            "delta": delta,
            "new_records_count": len(new_records),
        }, 0
    finally:
        if tmp:
            shutil.rmtree(tmp, ignore_errors=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify a world-model contribution or PR")
    parser.add_argument("folder")
    parser.add_argument("--base", help="earlier copy of the folder for append-only history verification")
    parser.add_argument("--git-base", help="git ref (e.g. origin/main) to compare against for append-only verification")
    parser.add_argument("--strict-no-new-informal", action="store_true", help="reject new informal definitions/hypotheses")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    result, code = verify(args.folder, args.base, args.git_base, args.strict_no_new_informal)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return code
    if not result["accepted"]:
        for e in result["errors"]:
            print(f"{e['code']} {e['where']}: {e['message']}")
        print(f"PR REJECTED: {len(result['errors'])} error(s)")
        return code
    m = result["metrics"]
    t, r = m["totals"], m["rates"]
    print(f"PR ACCEPTED: {m['name']} ({t['active_claims']} active claims, {t['verified_claims']} verified proofs, "
          f"{t['predictions_scored']}/{t['predictions']} predictions scored, {result['open_tasks']} open desk tasks)")
    if result["delta"]:
        d = result["delta"]
        print(f"  delta: +{d['new_records']} records | verified_proofs {d['verified_claims']:+d} | "
              f"fel_claims {d['fel_claims']:+d} | predictions_scored {d['predictions_scored']:+d} | "
              f"open_tasks {d['open_tasks']:+d} | points {d.get('points_earned', 0):+d}")
        if d.get("points_by_author"):
            parts = ", ".join(f"{a} {p:+d}" for a, p in d["points_by_author"].items())
            print(f"  points_by_author: {parts}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
