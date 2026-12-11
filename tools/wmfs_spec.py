#!/usr/bin/env python3
"""Render a spec written as a world model, such as WMFS_WM/, into a readable Markdown document (written by Claude).

Usage:
    wmfs_spec.py FOLDER [--out FILE]

The world model is the spec and this is only a view of it. Each definitions file is a section, in file-name order,
and its first record has the term "§ Heading". A term's prefix says how the record is shown:

    term: X    a row in a table of terms        field: kind.name   a row in a table of fields
    error: X   a row in a table of error codes  part: / choice: / leaf: X  rows in small tables
    step: X    a numbered step                  report: X          a bullet
    rule: X    a paragraph headed X             anything else      a bullet showing the statement (FEL vocabulary)

Hypotheses, the reasons for rules and claims about them, appear under the first definition they rest on. Those starting "Open question:" or
"Tentative" get their own sections. Rules that are Claude's proposals (origin author) are marked Proposed, and the
header counts what the owner has adopted. Only active definitions are shown: a superseded one gives way to its new
version.
"""
import argparse
import json
import sys
from pathlib import Path

from wmfs import Checker

TABLES = {
    "term": ("Term", "Meaning"),
    "error": ("Code", "Rejected when"),
    "part": ("Part", "Scope, failure and change"),
    "choice": ("Choice", "What WMFS leaves open"),
    "leaf": ("Leaf", "What it is, what a checker verifies and cannot decide, how it breaks"),
}


def prefix(term):
    head, sep, rest = term.partition(": ")
    return (head, rest) if sep and " " not in head else ("", term)


def cell(text):
    return text.replace("|", "\\|").replace("\n", " ")


def render(folder):
    checker = Checker(folder)
    if checker.run() is None:
        problems = "\n".join(f"{e['code']} {e['where']}: {e['message']}" for e in checker.errors[:20])
        raise SystemExit(f"the world model does not check, so it is not rendered:\n{problems}")
    meta = json.loads((Path(folder) / "wmfs.json").read_text(encoding="utf-8"))
    replaced = {r["supersedes"] for r in checker.records.values() if r["kind"] == "definition" and r["supersedes"]}
    retracted = {i for r in checker.records.values() if r["kind"] == "hypothesis" for i in r.get("retracts", ()) + r.get("archives", ())}
    replaced |= {r["supersedes"] for r in checker.records.values() if r["kind"] == "hypothesis" and r.get("supersedes")}

    # The definitions files in order, each line in order, skipping imports and replaced versions.
    sections = []
    definitions_dir = Path(folder) / "definitions"
    for path in sorted(p for p in definitions_dir.glob("*.jsonl")):
        rows = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                record = json.loads(line)
                if record["id"] not in replaced and record["id"] not in retracted:
                    rows.append(record)
        if rows:
            sections.append(rows)

    hypotheses = [r for r in checker.records.values() if r["kind"] == "hypothesis" and r["id"] not in replaced | retracted]
    open_questions = [h for h in hypotheses if h["text"].startswith("Open question:")]
    tentative = [h for h in hypotheses if h["text"].startswith("Tentative")]
    why = {}
    for h in hypotheses:
        if h in open_questions or h in tentative or h["evidence"]:
            continue
        first = next((p for p in h["from"] if checker.records.get(p, {}).get("kind") == "definition"), None)
        why.setdefault(first, []).append(h)

    definitions = [r for rows in sections for r in rows]
    adopted = sum(1 for r in definitions if checker.adopted(r))
    out = [f"# {meta['name']}", ""]
    out.append(f"Format {meta['format']}. Generated from the world model `{Path(folder).name}/` by `tools/wmfs_spec.py`; "
               f"the records are the spec and this is a view of them. {len(definitions)} definitions, "
               f"{len(hypotheses)} hypotheses, {len(checker.active_observations)} observations. "
               f"Adopted by the owner ({meta['owner']}): {adopted} of {len(definitions)}.")
    out.append("")

    def mark(record):
        return " *(Proposed)*" if record.get("origin") == "author" else ""

    def whys(record):
        lines = []
        for h in why.get(record["id"], []):
            lines.append(f"> **Hypothesis**{' *(Proposed)*' if h.get('origin') == 'author' else ''}: {h['text']}")
            lines.append("")
        return lines

    for rows in sections:
        head = rows[0]
        kind, heading = prefix(head["term"])
        if head["term"].startswith("§ "):
            out += [f"## {head['term'][2:]}", "", head["text"] + mark(head), ""]
            out += whys(head)
            rows = rows[1:]
        pending_whys = []
        index = 0
        while index < len(rows):
            kind, name = prefix(rows[index]["term"])
            group = []
            while index < len(rows) and prefix(rows[index]["term"])[0] == kind and (kind or rows[index]["form"] == "fel"):
                group.append(rows[index])
                index += 1
            if not group:
                group, index = [rows[index]], index + 1
            if kind in TABLES or kind == "field":
                if kind == "field":
                    out += ["| Kind | Field | Value |", "| --- | --- | --- |"]
                    for r in group:
                        record_kind, _, field = prefix(r["term"])[1].partition(".")
                        out.append(f"| {cell(record_kind)} | `{cell(field)}` | {cell(r['text'])}{mark(r)} |")
                else:
                    left, right = TABLES[kind]
                    out += [f"| {left} | {right} |", "| --- | --- |"]
                    for r in group:
                        label = prefix(r["term"])[1]
                        label = f"`{label}`" if kind == "error" else label
                        out.append(f"| {cell(label)} | {cell(r['text'])}{mark(r)} |")
                out.append("")
                for r in group:
                    pending_whys += whys(r)
            elif kind == "step":
                out += [f"{n}. **{prefix(r['term'])[1]}.** {r['text']}{mark(r)}" for n, r in enumerate(group, 1)] + [""]
                for r in group:
                    pending_whys += whys(r)
            elif kind == "report":
                out += [f"- {prefix(r['term'])[1]}{mark(r)}" for r in group] + [""]
            elif kind == "rule":
                for r in group:
                    out += [f"**{prefix(r['term'])[1]}.** {r['text']}{mark(r)}", ""]
                    out += whys(r)
            else:
                out += [f"- {r['text']}" + (" (FEL)" if r["form"] == "fel" else "") + mark(r) for r in group] + [""]
            out += pending_whys
            pending_whys = []

    if open_questions:
        out += ["## Open questions", "", "These need the owner's decision; until then the draft takes the stated default.", ""]
        out += [f"- {h['text'][len('Open question:'):].strip()}" for h in open_questions] + [""]
    if tentative:
        out += ["## Tentative ideas", ""]
        for h in tentative:
            out += [h["text"] + mark(h), ""]
    out += ["## Decisions and evidence", "", "The observations the rules and reasons rest on.", ""]
    for o in sorted(checker.active_observations.values(), key=lambda r: r["text"]):
        if o["agreement"] is None:
            out.append(f"- {o['text']}")
    links = [h for h in hypotheses if h["evidence"]]
    if links:
        out.append("")
        out += [f"- Evidence ({h['evidence']['relation']}, {h['evidence']['method']}): {h['text']}" for h in links]
    out += ["", "## Record ids", "",
            f"To adopt a rule, the owner runs `wmfs.py agree {Path(folder).name} ID`; to change one, anyone adds a new "
            "version whose `supersedes` names it.", "", "| Term | Id |", "| --- | --- |"]
    out += [f"| {cell(r['term'])} | `{r['id'][:19]}` |" for r in definitions]
    return "\n".join(out).rstrip() + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description="render a spec world model as Markdown")
    parser.add_argument("folder")
    parser.add_argument("--out")
    args = parser.parse_args(argv)
    text = render(args.folder)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
