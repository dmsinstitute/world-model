#!/usr/bin/env python3
"""Turn WordNet's noun hierarchy into FEL kind definitions for the gate (written by Claude).

Usage:
    import_wordnet.py OUT_JSONL [--wordnet ZIP] [--root LEMMA] [--depth N] [--limit N] [--glosses GLOSSES_JSONL]
                      [--existing FOLDER]

Each noun synset under the root becomes "A <name> is a kind of <parent>." with its first hypernym as the parent;
WordNet's entity is FEL's object. FEL needs one reading per name, so a synset is named by its first lemma that
is plain words, and only the most common sense of a lemma gets the bare lemma; other senses are qualified with
their parent ("bank_slope"). Instances (Einstein, Paris) and lemmas that would collide with FEL's own words
are left out. --glosses also writes each synset's gloss, for an LLM to formalize through `gate.py propose`.

--existing extends a world model that already holds some of these kinds: kinds it already states are left out,
and new kinds never take a name it already uses.

Then adopt the kinds with: gate.py add FOLDER OUT_JSONL --author wordnet-3.0
"""
import argparse
import json
import re
import sys
import zipfile
from collections import deque
from pathlib import Path

from fel import DIMENSIONS, KEYWORDS, PRONOUNS, UNIT_WORDS

DEFAULT_ZIP = Path.home() / "nltk_data" / "corpora" / "wordnet.zip"
WORD_RE = re.compile(r"[A-Za-z][A-Za-z0-9]*\Z")
ROOT = "00001740"  # entity.n.01
RESERVED = {w.lower() for w in KEYWORDS | PRONOUNS | set(UNIT_WORDS)} | {"named", "means"}


class Synset:
    def __init__(self, line):
        head, _, gloss = line.partition(" | ")
        fields = head.split()
        self.offset = fields[0]
        count = int(fields[3], 16)
        self.lemmas = [fields[4 + 2 * i] for i in range(count)]
        rest = fields[4 + 2 * count:]
        pointers = int(rest[0])
        self.hypernyms, self.hyponyms = [], []
        for i in range(pointers):
            symbol, target, pos = rest[1 + 4 * i: 4 + 4 * i]
            if pos == "n" and symbol == "@":
                self.hypernyms.append(target)
            elif pos == "n" and symbol == "~":
                self.hyponyms.append(target)
        self.gloss = gloss.strip()


def read(path):
    with zipfile.ZipFile(path) as archive:
        data = archive.read("wordnet/data.noun").decode("latin-1").splitlines()
        index = archive.read("wordnet/index.noun").decode("latin-1").splitlines()
    synsets = {}
    for line in data:
        if not line.startswith(" "):
            synset = Synset(line)
            synsets[synset.offset] = synset
    first_sense = {}
    for line in index:
        if line.startswith(" "):
            continue
        fields = line.split()
        senses = int(fields[2])
        first_sense[fields[0]] = fields[-senses]
    return synsets, first_sense


def plain(lemma):
    """The lemma as FEL words, or None if it cannot be one."""
    words = lemma.lower().split("_")
    if all(WORD_RE.match(w) for w in words) and not any(w in RESERVED for w in words) and lemma.lower() not in DIMENSIONS:
        return words
    return None


def article(name):
    return "An" if name[0] in "aeiou" else "A"


def select(synsets, root, depth, limit):
    """Synsets under root, breadth first, each reached through its first hypernym."""
    order, queue, seen = [], deque([(root, 0)]), {root}
    while queue and len(order) < limit:
        offset, level = queue.popleft()
        order.append(offset)
        if level == depth:
            continue
        for child in synsets[offset].hyponyms:
            if child not in seen and synsets[child].hypernyms[:1] == [offset]:
                seen.add(child)
                queue.append((child, level + 1))
    return order


def name_all(synsets, first_sense, order, preset=None, taken=()):
    names, taken = {ROOT: "object", **(preset or {})}, {"object"} | set(taken) | set((preset or {}).values())
    for offset in order:
        if offset == ROOT or offset in names:
            continue
        synset, parent = synsets[offset], names.get(synsets[offset].hypernyms[0]) if synsets[offset].hypernyms else None
        if parent is None:
            continue
        chosen = None
        for lemma in synset.lemmas:
            words = plain(lemma)
            if words and first_sense.get(lemma.lower()) == offset and " ".join(words) not in taken:
                chosen = " ".join(words)
                break
        if chosen is None:
            words = next((plain(lemma) for lemma in synset.lemmas if plain(lemma)), None)
            if words is None:
                continue
            qualifier = parent.split()[-1].split("_")[0]
            chosen = "_".join(words) + "_" + qualifier
            number = 2
            while chosen in taken:
                chosen = "_".join(words) + f"_{qualifier}{number}"
                number += 1
        names[offset] = chosen
        taken.add(chosen)
    return names


def extend(synsets, first_sense, names, folder):
    """Rename so the kinds a folder already states keep their names and no new kind reuses one of its words."""
    records = [json.loads(line) for path in sorted((folder / "definitions").glob("*.jsonl"))
               for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    terms = {r["term"] for r in records if r.get("term")}
    by_parent = {}
    for record in records:
        match = re.fullmatch(r"(?:A|An) (.+?) is a kind of (.+?)\.", record["text"])
        if match:
            by_parent.setdefault(match[2], set()).add(match[1])
    preset, used = {}, set()
    # Resolve parents first. A previous import may have used a different suffix
    # because another sense or a non-WordNet word already occupied the name.
    for offset in names:
        if offset == ROOT:
            continue
        synset = synsets[offset]
        parent_id = synset.hypernyms[0]
        if parent_id != ROOT and parent_id not in preset:
            continue
        parent = preset.get(parent_id, "object")
        available = by_parent.get(parent, set()) - used
        candidates = [names[offset]]
        candidates += [" ".join(words) for lemma in synset.lemmas
                       if (words := plain(lemma)) and first_sense.get(lemma.lower()) == offset]
        words = next((plain(lemma) for lemma in synset.lemmas if plain(lemma)), None)
        if words:
            base = "_".join(words) + "_" + parent.split()[-1].split("_")[0]
            candidates += sorted((term for term in available
                                  if re.fullmatch(re.escape(base) + r"(?:[2-9]|[1-9][0-9]+)?", term)),
                                 key=lambda term: (len(term), term))
        chosen = next((term for term in candidates if term in available), None)
        if chosen:
            preset[offset] = chosen
            used.add(chosen)
    return name_all(synsets, first_sense, list(names), preset, terms), set(preset)


def main(argv=None):
    parser = argparse.ArgumentParser(description="WordNet nouns to FEL kinds")
    parser.add_argument("out")
    parser.add_argument("--wordnet", default=str(DEFAULT_ZIP))
    parser.add_argument("--root", default="entity", help="a noun lemma; its most common sense is the root")
    parser.add_argument("--depth", type=int, default=6)
    parser.add_argument("--limit", type=int, default=2000)
    parser.add_argument("--glosses")
    parser.add_argument("--existing", metavar="FOLDER", help="a world model to extend")
    args = parser.parse_args(argv)
    synsets, first_sense = read(args.wordnet)
    root = first_sense.get(args.root.lower().replace(" ", "_"))
    if root is None:
        print(f"no noun {args.root!r} in WordNet", file=sys.stderr)
        return 2
    order = select(synsets, ROOT, 10 ** 6, 10 ** 9) if root != ROOT else None
    names = name_all(synsets, first_sense, order or select(synsets, ROOT, args.depth, args.limit))
    if root != ROOT:
        wanted = set(select(synsets, root, args.depth, args.limit))
        path, current = [], root
        while current != ROOT and synsets[current].hypernyms:
            current = synsets[current].hypernyms[0]
            path.append(current)
        wanted |= set(path)
        names = {offset: name for offset, name in names.items() if offset in wanted or offset == ROOT}
    stated = set()
    if args.existing:
        names, stated = extend(synsets, first_sense, names, Path(args.existing))
    proposals, glosses = [], []
    for offset, name in names.items():
        if offset == ROOT or offset in stated:
            continue
        parent = names[synsets[offset].hypernyms[0]]
        proposals.append({"kind": "definition", "term": name, "text": f"{article(name)} {name} is a kind of {parent}."})
        glosses.append({"term": name, "wordnet": offset, "source": f"WordNet 3.0 noun {offset}, {name}: {synsets[offset].gloss}"})
    Path(args.out).write_text("".join(json.dumps(p) + "\n" for p in proposals), encoding="utf-8")
    if args.glosses:
        Path(args.glosses).write_text("".join(json.dumps(g) + "\n" for g in glosses), encoding="utf-8")
    print(f"wrote {len(proposals)} kind(s) to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
