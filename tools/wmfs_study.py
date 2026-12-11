"""Print a WMFS world model as a study guide, every record after its prerequisites.

A hypothesis's prerequisites are its from list. An informal definition has no
field naming the words it is built from, so its prerequisites are the live
definitions whose terms its text mentions. A term with a sense, like
"differential (manifolds)", is matched by its bare word; when several senses
match, the ones written earlier in the folder are taken, as a word means the
sense in force when the record was written. Among records whose prerequisites
are all met, folder order decides. Standard library only.

    python3 tools/wmfs_study.py Frankel_WM > study.md
"""
import heapq
import json
import re
import sys
from pathlib import Path

from wmfs_view import records


def live(folder):
    """Definitions and hypotheses in folder order, minus anything superseded, retracted or archived."""
    definitions = [r for path in sorted((folder / "definitions").rglob("*.jsonl")) for r in records(path)]
    hypotheses = list(records(folder / "hypotheses.jsonl"))
    set_aside = set()
    for record in definitions + hypotheses:
        if record.get("supersedes"):
            set_aside.add(record["supersedes"])
        set_aside.update(record.get("retracts", ()), record.get("archives", ()))
    return [r for r in definitions + hypotheses
            if r["id"] not in set_aside and not r.get("retracts") and not r.get("archives")]


def words(term):
    """The phrases that mention a term: its bare word, each part of an "X and Y" term, and plurals."""
    bare = re.sub(r"\s*\(.*?\)", "", term).strip()
    return [re.compile(r"\b" + re.escape(part) + r"s?\b", re.IGNORECASE) for part in bare.split(" and ")]


def prerequisites(items):
    position = {r["id"]: n for n, r in enumerate(items)}
    by_word = {}
    for r in items:
        if r["kind"] == "definition":
            by_word.setdefault(re.sub(r"\s*\(.*?\)", "", r["term"]).strip().lower(), []).append(r)
    needs = {}
    for r in items:
        if r["kind"] == "hypothesis":
            needs[r["id"]] = [p for p in r["from"] if p in position]
            continue
        found = []
        for senses in by_word.values():
            if any(s is r for s in senses):
                continue
            if any(w.search(r["text"]) for w in words(senses[0]["term"])):
                earlier = [s for s in senses if position[s["id"]] < position[r["id"]]]
                found += [s["id"] for s in earlier or senses]
        needs[r["id"]] = found
    return needs


def order(items, needs):
    """Kahn's algorithm; records on a cycle are returned separately.

    Among ready records a hypothesis goes first, so a theorem or example follows the definitions it needs instead of
    waiting for every definition; then folder order decides.
    """
    position = {r["id"]: (r["kind"] != "hypothesis", n) for n, r in enumerate(items)}
    waiting = {r["id"]: len(set(needs[r["id"]])) for r in items}
    users = {}
    for record, premises in needs.items():
        for p in set(premises):
            users.setdefault(p, []).append(record)
    ready = [position[i] for i, n in waiting.items() if n == 0]
    heapq.heapify(ready)
    done = []
    while ready:
        record = items[heapq.heappop(ready)[1]]
        done.append(record)
        for user in users.get(record["id"], ()):
            waiting[user] -= 1
            if waiting[user] == 0:
                heapq.heappush(ready, position[user])
    placed = {r["id"] for r in done}
    return done, [r for r in items if r["id"] not in placed]


def name(record):
    """A definition's term; for a claim, its own label ("Chain rule") or else its opening words."""
    if record["kind"] == "definition":
        return record["term"]
    text = re.sub(r"^\(\d+(\.\d+)*\)\s*", "", record["text"])
    label, colon, rest = text.partition(":")
    if colon and len(label) <= 30 and label.lower() not in ("example", "non-example"):
        return label
    if colon and label.lower() in ("example", "non-example"):
        text = f"{label.lower()}: {rest.strip()}"
    return text if len(text) <= 50 else text[:50].rsplit(" ", 1)[0] + "…"


def study(folder):
    folder = Path(folder)
    items = live(folder)
    needs = prerequisites(items)
    done, cyclic = order(items, needs)
    names = {r["id"]: name(r) for r in items}
    number = {r["id"]: n for n, r in enumerate(done, 1)}
    title = json.loads((folder / "wmfs.json").read_text())["name"]
    out = [f"# {title}: study order", "",
           f"{len(done)} records, each after everything it rests on.", ""]
    for r in done:
        label = f"**{r['term']}**" if r["kind"] == "definition" else "*claim*"
        prior = ", ".join(f"{number[p]} {names[p]}" for p in dict.fromkeys(needs[r["id"]]))
        out.append(f"{number[r['id']]}. {label}: {r['text']}")
        out.append(f"   - needs: {prior or 'nothing in this model'}")
    if cyclic:
        out += ["", "## On a prerequisite cycle", ""]
        out += [f"- {names[r['id']]} `{r['id'][7:19]}`" for r in cyclic]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.stdout.write(study(sys.argv[1] if len(sys.argv) > 1 else "."))
