#!/usr/bin/env python3
"""Turn WordNet's verbs and adjectives into FEL word definitions for the gate (written by Claude).

Usage:
    import_wordnet_words.py OUT_JSONL [--wordnet ZIP] [--glosses GLOSSES_JSONL] [--existing FOLDER]
                                      [--verbs-only | --adjectives-only]

Verbs: each verb lemma takes its most common sense, and that sense's sentence frames give the slots.
WordNet's "Somebody ----s something" becomes "An organism X <verb>s an object Y.", so "somebody" is an
organism (people and animals) and "something" is any object. Frames with the same shape merge, and a slot is
an organism only if every merged frame says somebody there. Frames with clauses, infinitives or a bare "PP"
are left out, since FEL has no slot types for them yet.

Adjectives: each adjective lemma becomes "An object X is <adjective>.", so "X is hungry" and "X is not hungry"
can be written.

Only one sense per lemma is imported, because FEL needs one reading per sentence; a lemma that would collide
with FEL's own words is left out. The words have no definitions beyond their slots: they are primitives whose
meaning is the WordNet gloss, which --glosses writes for later formalizing.

Then adopt them with: gate.py add FOLDER OUT_JSONL --author wordnet-3.0
"""
import argparse
import json
import re
import sys
import zipfile
from pathlib import Path

from import_wordnet import DEFAULT_ZIP, RESERVED, plain

SOMEBODY, SOMETHING = "organism", "object"
# WordNet's verb frames that FEL can state: (subject, rest), with "Y"/"Z" as slots and other items as words.
FRAMES = {
    1: (SOMETHING, ()),
    2: (SOMEBODY, ()),
    8: (SOMEBODY, (("Y", SOMETHING),)),
    9: (SOMEBODY, (("Y", SOMEBODY),)),
    10: (SOMETHING, (("Y", SOMEBODY),)),
    11: (SOMETHING, (("Y", SOMETHING),)),
    12: (SOMETHING, ("to", ("Y", SOMEBODY))),
    13: (SOMEBODY, ("on", ("Y", SOMETHING))),
    14: (SOMEBODY, (("Y", SOMEBODY), ("Z", SOMETHING))),
    15: (SOMEBODY, (("Y", SOMETHING), "to", ("Z", SOMEBODY))),
    16: (SOMEBODY, (("Y", SOMETHING), "from", ("Z", SOMEBODY))),
    17: (SOMEBODY, (("Y", SOMEBODY), "with", ("Z", SOMETHING))),
    18: (SOMEBODY, (("Y", SOMEBODY), "of", ("Z", SOMETHING))),
    19: (SOMEBODY, (("Y", SOMETHING), "on", ("Z", SOMEBODY))),
    27: (SOMEBODY, ("to", ("Y", SOMEBODY))),
    31: (SOMEBODY, (("Y", SOMETHING), "with", ("Z", SOMETHING))),
}
IRREGULAR = {"have": "has", "do": "does", "go": "goes", "be": None}
EXTRA_RESERVED = {"means", "named", "is", "it"}


def third_person(verb):
    """The present-tense form after "he/she/it": chase -> chases, carry -> carries, look up -> looks up."""
    first, *rest = verb
    if first in IRREGULAR:
        form = IRREGULAR[first]
        if form is None:
            return None
    elif first.endswith(("s", "x", "z", "ch", "sh", "o")):
        form = first + "es"
    elif first.endswith("y") and len(first) > 1 and first[-2] not in "aeiou":
        form = first[:-1] + "ies"
    else:
        form = first + "s"
    return [form, *rest]


def article(name):
    return "An" if name[0] in "aeiou" else "A"


def phrase(type_, name):
    return f"{article(type_).lower()} {type_} {name}"


def read_index(archive, pos):
    """Lemma -> synset offsets, most common sense first."""
    senses = {}
    for line in archive.read(f"wordnet/index.{pos}").decode("latin-1").splitlines():
        if line.startswith(" "):
            continue
        fields = line.split()
        count = int(fields[2])
        senses[fields[0]] = fields[-count:]
    return senses


def read_data(archive, pos):
    """Offset -> (lemmas, frames as [(number, word index or 0)], gloss)."""
    synsets = {}
    for line in archive.read(f"wordnet/data.{pos}").decode("latin-1").splitlines():
        if line.startswith(" "):
            continue
        head, _, gloss = line.partition(" | ")
        fields = head.split()
        count = int(fields[3], 16)
        lemmas = [re.sub(r"\(.*\)$", "", fields[4 + 2 * i]).lower() for i in range(count)]
        rest = fields[4 + 2 * count:]
        pointers = int(rest[0])
        rest = rest[1 + 4 * pointers:]
        frames = []
        if pos == "verb" and rest:
            for i in range(int(rest[0])):
                frames.append((int(rest[2 + 3 * i]), int(rest[3 + 3 * i], 16)))
        synsets[fields[0]] = (lemmas, frames, gloss.strip())
    return synsets


def usable(words):
    return words is not None and not any(w in RESERVED or w in EXTRA_RESERVED for w in words)


def verb_words(archive, taken):
    index, synsets = read_index(archive, "verb"), read_data(archive, "verb")
    proposals, glosses = [], []
    for lemma, offsets in sorted(index.items()):
        words = plain(lemma)
        form = third_person(words) if usable(words) else None
        if form is None or not usable(form):
            continue
        lemmas, frames, gloss = synsets[offsets[0]]
        position = lemmas.index(lemma) + 1 if lemma in lemmas else None
        shapes = {}
        for number, word_index in frames:
            if number not in FRAMES or (word_index and word_index != position):
                continue
            subject, rest = FRAMES[number]
            shape = tuple(item if isinstance(item, str) else item[0] for item in rest)
            types = [subject] + [item[1] for item in rest if not isinstance(item, str)]
            merged = shapes.get(shape)
            shapes[shape] = types if merged is None else [a if a == b else SOMETHING for a, b in zip(merged, types)]
        for shape, types in shapes.items():
            label = " ".join(["X", *shape])
            term = f"{' '.join(form)} [{label}]"
            if term in taken:
                continue
            slots = [{"name": "X", "type": types[0]}]
            text = [article(types[0]), types[0], "X", *form]
            fillers = iter(types[1:])
            for item in shape:
                if item in ("Y", "Z"):
                    type_ = next(fillers)
                    slots.append({"name": item, "type": type_})
                    text.append(phrase(type_, item))
                else:
                    text.append(item)
            proposals.append({"kind": "definition", "term": term, "subkind": "word", "slots": slots,
                              "text": " ".join(text) + "."})
            glosses.append({"term": term, "source": f"WordNet 3.0 verb {offsets[0]}, {lemma}: {gloss}"})
            taken.add(term)
    return proposals, glosses


def adjective_words(archive, taken):
    index, synsets = read_index(archive, "adj"), read_data(archive, "adj")
    proposals, glosses = [], []
    for lemma, offsets in sorted(index.items()):
        words = plain(lemma)
        if not usable(words):
            continue
        name = " ".join(words)
        term = f"{name} [adjective]"
        if term in taken:
            continue
        proposals.append({"kind": "definition", "term": term, "subkind": "word",
                          "slots": [{"name": "X", "type": SOMETHING}], "text": f"An object X is {name}."})
        glosses.append({"term": term, "source": f"WordNet 3.0 adjective {offsets[0]}, {lemma}: {synsets[offsets[0]][2]}"})
        taken.add(term)
    return proposals, glosses


def main(argv=None):
    parser = argparse.ArgumentParser(description="WordNet verbs and adjectives as FEL words")
    parser.add_argument("out")
    parser.add_argument("--wordnet", default=str(DEFAULT_ZIP))
    parser.add_argument("--glosses")
    parser.add_argument("--existing", metavar="FOLDER", help="leave out terms this world model already defines")
    only = parser.add_mutually_exclusive_group()
    only.add_argument("--verbs-only", action="store_true")
    only.add_argument("--adjectives-only", action="store_true")
    args = parser.parse_args(argv)
    taken = set()
    if args.existing:
        for path in sorted((Path(args.existing) / "definitions").glob("*.jsonl")):
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    taken.add(json.loads(line).get("term"))
    proposals, glosses = [], []
    with zipfile.ZipFile(args.wordnet) as archive:
        if not args.adjectives_only:
            found = verb_words(archive, taken)
            proposals += found[0]
            glosses += found[1]
        if not args.verbs_only:
            found = adjective_words(archive, taken)
            proposals += found[0]
            glosses += found[1]
    Path(args.out).write_text("".join(json.dumps(p) + "\n" for p in proposals), encoding="utf-8")
    if args.glosses:
        Path(args.glosses).write_text("".join(json.dumps(g) + "\n" for g in glosses), encoding="utf-8")
    print(f"wrote {len(proposals)} word(s) to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
