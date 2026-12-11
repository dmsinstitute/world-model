"""Print the current state of a WMFS world model as Markdown.

The record files are append-only logs; this derives what is live from them:
the newest definition of each term, hypotheses not superseded, retracted or
archived, and lists of what was set aside. Standard library only.

    python3 tools/wmfs_view.py DMST_WM > view.md
"""
import json
import sys
from pathlib import Path


def records(path):
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            yield json.loads(line)


def origin(record):
    return {"owner": "owner", "author": "author", "author-approved-by-owner": "author, approved"}.get(record.get("origin"), "untagged")


def view(folder):
    folder = Path(folder)
    definitions = [r for path in sorted((folder / "definitions").rglob("*.jsonl")) for r in records(path)]
    hypotheses = list(records(folder / "hypotheses.jsonl"))
    observations = list(records(folder / "observations.jsonl"))

    superseded, retracted, archived = {}, {}, {}
    for record in definitions + hypotheses:
        if record.get("supersedes"):
            superseded[record["supersedes"]] = record["id"]
        for target in record.get("retracts", ()):
            retracted[target] = record["id"]
        for target in record.get("archives", ()):
            archived[target] = record["id"]
    set_aside = superseded.keys() | retracted.keys() | archived.keys()

    out = [f"# {json.loads((folder / 'wmfs.json').read_text())['name']}: current view", ""]
    live_defs = sorted((r for r in definitions if r["id"] not in set_aside), key=lambda r: r["term"])
    live_hyps = [r for r in hypotheses if r["id"] not in set_aside and not r.get("retracts") and not r.get("archives")]
    out += [f"{len(live_defs)} live definitions, {len(live_hyps)} live hypotheses, {len(observations)} observations. "
            f"Set aside: {len(superseded)} superseded, {len(retracted)} retracted, {len(archived)} archived.", ""]

    out += ["## Definitions", ""]
    out += [f"- **{r['term']}** ({origin(r)}): {r['text']}" for r in live_defs]
    out += ["", "## Hypotheses", ""]
    out += [f"- ({origin(r)}) {r['text']} `{r['id'][7:19]}`" for r in live_hyps]
    for title, table in (("Retracted", retracted), ("Archived", archived)):
        rows = [r for r in definitions + hypotheses if r["id"] in table]
        if rows:
            out += ["", f"## {title}", ""]
            out += [f"- {r.get('term', '')} {r['text']} `{r['id'][7:19]}`".replace("-  ", "- ") for r in rows]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.stdout.write(view(sys.argv[1] if len(sys.argv) > 1 else "."))
