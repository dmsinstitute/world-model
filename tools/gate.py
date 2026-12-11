#!/usr/bin/env python3
"""The gate: check proposed FEL records and adopt them automatically when they pass (written by Claude).

Usage:
    gate.py add FOLDER PROPOSALS_JSONL [--author NAME]
    gate.py propose FOLDER (--source TEXT | --source-file FILE) [--model MODEL] [--tries N] [--dry-run]

A proposal is a short record: a definition {kind, term, subkind, slots, text} (optionally supersedes and lean),
or a hypothesis {kind, text, from} with an optional proof: a FEL proof {"steps": [...]} checked by fel.py in
milliseconds, or a Lean tactic script (a string), which needs Lean and so is slow. The gate fills in owner, author,
time, form, uses and id, appends the batch to a scratch copy of the folder and runs the full checker on it.
A batch is adopted only if the checker accepts it and, when it adds axioms, Lean cannot prove False from
them. Adopted definitions get an agreement observation, so no person has to approve them. `propose` asks an
LLM to write the proposals and sends the checker's errors back until the batch passes or the tries run out.
"""
import argparse
import datetime
import hashlib
import json
import sys
from pathlib import Path

import fel_lean
import felmath
from fel import Environment, FLError
from fel_lean import LEAN_VERIFIER
from wmfs import VERIFIER, Checker, folder_digest, record_id

DEFAULT_MODEL = "claude-opus-5-5"
GATE_FILE = "definitions/gate.jsonl"
PROPOSAL_SCHEMA = {
    "type": "object",
    "properties": {
        "records": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "kind": {"type": "string", "enum": ["definition", "hypothesis"]},
                    "term": {"type": "string"},
                    "subkind": {"type": "string", "enum": ["word", "axiom", "assumption", ""]},
                    "slots": {"type": "array", "items": {
                        "type": "object", "properties": {"name": {"type": "string"}, "type": {"type": "string"}},
                        "required": ["name", "type"], "additionalProperties": False}},
                    "text": {"type": "string"},
                    "from": {"type": "array", "items": {"type": "string"}},
                    "proof": {"type": "string"},
                },
                "required": ["kind", "term", "subkind", "slots", "text", "from", "proof"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["records"],
    "additionalProperties": False,
}
INSTRUCTIONS = """You write FEL (Formal English Language) records for a world model. FEL is restricted English with
exactly one reading per sentence; a checker accepts or rejects every record, and nothing is translated for you.

Definition forms (kind "definition", subkind "word"):
- A kind: "A motor is a kind of actuator."  (the root kind is "object"; quantity kinds may extend a dimension
  such as voltage, current, mass, length, time, force, energy, power, temperature, ratio)
- A named thing: "A battery named battery_1."
- A primitive relation, with typed slots: "A motor M drives a propeller P."  slots [{"name":"M","type":"motor"},
  {"name":"P","type":"propeller"}]
- A quantity or part: "The voltage of a battery B is a voltage."  slots [{"name":"B","type":"battery"}]
- A defined word: "A battery B is safe means the voltage of B is at most 16.8 V."
Subkind "axiom" is a statement taken as always true (use rarely); subkind "assumption" is a frame that
conclusions rest on explicitly. Statements use: not, and, or (parenthesize when mixing), "if ..., then ...",
"every motor M, ...", "some motor M, ...", "is", "is at least", "is at most", "is between X and Y",
"the sum/difference/product/quotient of X and Y", numbers with SI units (V, A, W, kg, g, m, s, N, J, ...).
No pronouns. Every word must already be defined or be defined earlier in your batch.

For a hypothesis (kind "hypothesis") give from: the ids of the records it rests on, and optionally proof. Prefer a
FEL proof, written as a JSON string {"steps": [{"rule": ..., "statement": ..., "from": [earlier step numbers]}]}.
Rules: premise (with "record": an id from from), unfold, fold, and_intro, and_elim, or_intro, cases, modus_ponens,
assume, discharge, instantiate, generalize, witness, contradiction, excluded_middle, substitute, and compute, which
settles numeric statements exactly, including square root, exponential, natural logarithm, sine, cosine, tangent,
absolute value and pi. Only if that cannot work, proof may be a Lean 4 tactic script proving it from those records (each assumption, observation or earlier claim is a hypothesis named
fel_<first 12 hex digits of its id>; the tactic fel_auto unfolds meanings and tries arithmetic and logic).
Leave fields that do not apply empty ("" or [])."""


def proof_file(proof):
    """(verifier, suffix, file text) for a proposal's proof, or None. A dict, or a string holding a JSON object,
    is a FEL proof; any other string is a Lean tactic script."""
    if isinstance(proof, str):
        proof = proof.strip()
        if proof.startswith("{"):
            try:
                proof = json.loads(proof)
            except ValueError:
                pass
    if isinstance(proof, dict):
        return VERIFIER, "json", json.dumps(proof, ensure_ascii=False, sort_keys=True) + "\n"
    if proof:
        return LEAN_VERIFIER, "lean", proof + "\n"
    return None


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# Fields a proposal may set beyond the basics; "#N" in any of them names record N of the same batch.
OPTIONAL = {
    "definition": ("origin", "regime"),
    "hypothesis": ("origin", "prediction", "evidence", "supersedes", "retracts", "archives"),
    "observation": ("origin", "link", "link_sha256", "measured", "conditions", "intervention", "release"),
}


_UNRESOLVED = object()


def resolve(value, final):
    """Replace "#N" references with the id record N of the batch got; _UNRESOLVED while one is still unknown."""
    if isinstance(value, str) and value.startswith("#") and value[1:].isdigit():
        return final.get(f"pending-{value[1:]}", _UNRESOLVED)
    if isinstance(value, list):
        items = [resolve(item, final) for item in value]
        return _UNRESOLVED if any(item is _UNRESOLVED for item in items) else items
    if isinstance(value, dict):
        items = {key: resolve(item, final) for key, item in value.items()}
        return _UNRESOLVED if any(item is _UNRESOLVED for item in items.values()) else items
    return value


class Gate:
    def __init__(self, folder, author="fel-gate", adopt=True, definitions_file=GATE_FILE):
        """adopt=False only appends: definitions by another author stay proposals until the owner agrees."""
        self.folder = Path(folder)
        self.author = author
        self.adopt = adopt
        self.definitions_file = definitions_file
        self.owner = json.loads((self.folder / "wmfs.json").read_text(encoding="utf-8"))["owner"]

    def current(self):
        checker = Checker(self.folder)
        cached = checker.cache.result
        if isinstance(cached, dict) and cached.get("folder") == folder_digest(self.folder):
            checker.load()  # accepted before and unchanged since: read it, do not check it again
            return checker
        if checker.run() is None:
            raise SystemExit(f"the world model at {self.folder} does not check: {checker.errors[:3]}")
        return checker

    def complete(self, proposals, checker, at):
        """Turn short proposals into full records.

        The whole batch shares one time, so its words resolve in one environment: the active definitions plus the
        batch, exactly as the checker will see them. A hypothesis may name a record of the same batch in from as
        "#N", its position in the batch.
        """
        definitions = [r for r in checker.records.values() if r["kind"] == "definition" and r["form"] == "fel"]
        drafts = []
        for number, proposal in enumerate(proposals):
            kind = proposal.get("kind", "definition")
            if kind not in ("definition", "observation", "hypothesis"):
                raise ProposalError(number, FLError("GATE_KIND", f"cannot propose a {kind} record"))
            form = proposal.get("form", "fel")
            if form not in ("fel", "informal"):
                raise ProposalError(number, FLError("GATE_KIND", "form must be fel or informal"))
            record = {"kind": kind, "owner": self.owner, "author": self.author, "at": at, "form": form,
                      "text": proposal["text"].strip(), "id": f"pending-{number}"}
            if kind == "definition":
                record.update(term=proposal["term"], subkind=proposal.get("subkind") or "word",
                              slots=[{"name": s["name"], "type": s["type"]} for s in proposal.get("slots", [])],
                              supersedes=proposal.get("supersedes"))
                if proposal.get("lean"):
                    record["lean"] = proposal["lean"]
            elif kind == "observation":
                # A reading stated in FEL; conclusions must take it as a premise, so trusting it stays explicit.
                record.update(link=None, link_sha256=None, measured=None, agreement=None)
            else:
                record.update({"from": list(proposal.get("from", [])), "checked": None, "prediction": None, "evidence": None})
            for field in OPTIONAL[kind]:
                if proposal.get(field) is not None:
                    record[field] = proposal[field]
            drafts.append(record)
        batch = [r for r in drafts if r["kind"] == "definition" and r["form"] == "fel"]
        replaced = {r["supersedes"] for r in definitions + batch if r["supersedes"]}
        env = Environment([r for r in definitions if r["id"] not in replaced] + batch)
        uses = {}
        for number, record in enumerate(drafts):
            if record["form"] != "fel":
                uses[record["id"]] = set()
                continue
            try:
                if record["kind"] == "definition":
                    if record["id"] in env.errors:
                        raise env.errors[record["id"]]
                    uses[record["id"]] = env.uses.get(record["id"], set())
                else:
                    uses[record["id"]] = env.parse(record["text"]).uses
            except FLError as error:
                raise ProposalError(number, error) from None
        final, proofs = {}, {}
        pendings = [record["id"] for record in drafts]
        while len(final) < len(drafts):
            progressed = False
            for number, pending in enumerate(pendings):
                record = drafts[number]
                if pending in final or any(u.startswith("pending-") and u not in final for u in uses[pending]):
                    continue
                done = {key: value for key, value in record.items() if key != "id"}
                links = {field: resolve(done[field], final) for field in ("from", "supersedes", *OPTIONAL[record["kind"]]) if field in done}
                if any(value is _UNRESOLVED for value in links.values()):
                    continue
                done.update(links)
                if record["form"] == "fel":
                    done["uses"] = sorted(final.get(u, u) for u in uses[pending])
                if record["kind"] == "hypothesis":
                    raw_proof = proposals[number].get("proof")
                    if isinstance(raw_proof, str) and raw_proof.strip().startswith("{"):
                        try:
                            raw_proof = json.loads(raw_proof)
                        except ValueError:
                            pass
                    if isinstance(raw_proof, dict):
                        resolved_proof = resolve(raw_proof, final)
                        if resolved_proof is _UNRESOLVED:
                            continue
                        raw_proof = resolved_proof
                    proof = proof_file(raw_proof)
                    if proof:
                        verifier, suffix, text = proof
                        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
                        done["checked"] = {"verifier": verifier, "ref": f"proofs/{digest}.{suffix}"}
                        proofs[f"{digest}.{suffix}"] = text
                done["id"] = record_id(done)
                final[pending] = done["id"]
                drafts[number] = done
                progressed = True
            if not progressed:
                raise ProposalError(0, FLError("GATE_ORDER", "the batch refers to itself in a cycle"))
        return drafts, proofs

    def agreements(self, records, at):
        if not self.adopt:
            return []
        adopted = []
        for record in records:
            if record["kind"] == "definition" and not (record["owner"] == self.owner and record["author"] == self.owner):
                observation = {"kind": "observation", "owner": self.owner, "author": self.owner, "at": at,
                               "form": "informal", "text": f"Adopted automatically by the gate: {record['text']}",
                               "link": None, "link_sha256": None, "measured": None,
                               "agreement": {"action": "agree", "definition": record["id"]}}
                observation["id"] = record_id(observation)
                adopted.append(observation)
        return adopted

    def write(self, folder, records, proofs):
        (folder / self.definitions_file).parent.mkdir(parents=True, exist_ok=True)
        with (folder / self.definitions_file).open("a", encoding="utf-8") as definitions, \
                (folder / "hypotheses.jsonl").open("a", encoding="utf-8") as hypotheses, \
                (folder / "observations.jsonl").open("a", encoding="utf-8") as observations:
            files = {"definition": definitions, "hypothesis": hypotheses, "observation": observations}
            for record in records:
                files[record["kind"]].write(json.dumps(record, sort_keys=True, ensure_ascii=False) + "\n")
        if proofs:
            (folder / "proofs").mkdir(exist_ok=True)
            for name, text in proofs.items():
                (folder / "proofs" / name).write_text(text, encoding="utf-8")

    def overlay(self, records, proofs):
        """The batch as lines appended to the folder's files, and its proof files, without writing anything."""
        files = {"definition": str(self.definitions_file), "hypothesis": "hypotheses.jsonl", "observation": "observations.jsonl"}
        lines = {}
        for record in records:
            lines.setdefault(files[record["kind"]], []).append(json.dumps(record, sort_keys=True, ensure_ascii=False) + "\n")
        return lines, {f"proofs/{name}": text.encode("utf-8") for name, text in proofs.items()}

    def trial(self, records, proofs, preparsed=None):
        """Run the full checker with the batch added; return a list of problems.

        The batch is laid over the folder in memory, and the checker's cache means only the batch, and whatever
        it changes, is actually checked.
        """
        lines, files = self.overlay(records, proofs)
        checker = Checker(self.folder, extra=lines, extra_proofs=files, preparsed=preparsed)
        if checker.run() is None:
            return [f"{e['code']} {self.describe(e['where'], records)}: {e['message']}" for e in checker.errors]
        axioms = any(r["kind"] == "definition" and r["subkind"] == "axiom" for r in records)
        # The math words fel.py computes itself are known; any other link must be checked by Lean.
        links = any(r.get("lean") and r["lean"] not in felmath.FUNCTIONS for r in records)
        if axioms or links:
            # Links into Mathlib must name real constants of the right type, and axioms must not prove False.
            checker.lean_wanted = True
            world, result, _ = fel_lean.verify(checker, probe=axioms)
            if not result.ran:
                return [f"cannot run Lean on the new axioms or links: {result.problem}"]
            ids = {r["id"] for r in records}
            for owner, messages in result.errors.items():
                if owner in ids:
                    return [f"FEL_LEAN {self.describe(owner, records)}: {messages[0]}"]
            if axioms and fel_lean.proved(result, "fel_probe"):
                return ["Lean proves False from the axioms with this batch added; it would make every statement provable"]
        return []

    @staticmethod
    def describe(where, records):
        for number, record in enumerate(records):
            if record["id"] == where:
                return f"proposal {number} ({record['text'][:60]})"
        return where

    def add(self, proposals):
        """Check a batch and adopt it if it passes. Returns (adopted records, problems)."""
        checker = self.current()
        at = now()
        try:
            records, proofs = self.complete(proposals, checker, at)
        except ProposalError as error:
            return [], [str(error)]
        problems = self.trial(records, proofs, checker.parsed)
        if problems:
            return [], problems
        records += self.agreements(records, at)
        self.write(self.folder, records, proofs)
        return records, []

    def vocabulary(self, checker, limit=400):
        lines = []
        for record in sorted(checker.records.values(), key=lambda r: r["at"]):
            if record["form"] == "fel" and record["kind"] in ("definition", "hypothesis", "observation"):
                label = record.get("subkind", record["kind"])
                lines.append(f"{record['id']} [{label}] {record['text']}")
        return "\n".join(lines[-limit:]) or "(empty)"

    def examples(self, checker, source="", limit=5):
        """Read-only references, ranked by overlap with the input; never proposed facts."""
        import re
        words = set(re.findall(r"[a-z_]+", source.lower())) - {"a", "an", "the", "is", "of", "and", "to"}
        candidates = [r for r in checker.records.values()
                      if r["form"] == "fel" and r["kind"] in ("definition", "hypothesis", "observation")
                      and (r["kind"] != "definition" or r["id"] not in checker.superseded_ids())]
        candidates.sort(key=lambda r: (-len(words & set(re.findall(r"[a-z_]+", r["text"].lower()))), r["id"]))
        lines = ["Reference statements only: examples of wording, not suggested facts or new evidence."]
        for record in candidates[:limit]:
            lines.append(f"{record['id']} [{record['kind']}] {record['text']}")
        if not candidates:
            lines.append('Standalone syntax example (defines a new kind): {"kind":"definition", "term":"example device", "text":"An example device is a kind of object."}')
        return "\n".join(lines)

    def propose(self, source, client=None, model=DEFAULT_MODEL, tries=4, dry_run=False, log=print):
        """Ask an LLM for FEL records covering source; retry with the checker's errors until accepted."""
        client = client or make_client()
        checker = self.current()
        messages = [{"role": "user", "content": (
            f"Current vocabulary (id, kind, text):\n{self.vocabulary(checker)}\n\n"
            f"{self.examples(checker, source)}\n\n"
            f"Write FEL records that state what this source says, defining any words you need first:\n\n{source}")}]
        for attempt in range(1, tries + 1):
            reply, proposals = ask(client, model, messages)
            log(f"attempt {attempt}: {len(proposals)} record(s) proposed")
            if dry_run:
                at = now()
                try:
                    records, proofs = self.complete(proposals, checker, at)
                    problems = self.trial(records, proofs, checker.parsed)
                except ProposalError as error:
                    records, problems = [], [str(error)]
                if not problems:
                    return records, []
            else:
                records, problems = self.add(proposals)
                if not problems:
                    return records, []
            for problem in problems[:10]:
                log(f"  rejected: {problem}")
            messages += [{"role": "assistant", "content": reply},
                         {"role": "user", "content": "The checker rejected the batch:\n" + "\n".join(problems[:20])
                          + "\n\n" + self.examples(checker, source)
                          + "\nFix the records and send the whole batch again."}]
        return [], problems


class ProposalError(Exception):
    def __init__(self, number, error):
        super().__init__(f"proposal {number}: {error.code}: {error.reason}")


def make_client():
    try:
        import anthropic
    except ImportError:
        raise SystemExit("propose needs the Anthropic SDK: pip install anthropic") from None
    return anthropic.Anthropic()


def ask(client, model, messages):
    """One structured request; returns the raw reply text and the list of proposals."""
    response = client.beta.messages.create(
        model=model,
        max_tokens=16000,
        system=INSTRUCTIONS,
        messages=messages,
        thinking={"type": "adaptive"},
        output_config={"effort": "high", "format": {"type": "json_schema", "schema": PROPOSAL_SCHEMA}},
        betas=["server-side-fallback-2026-07-01"],
        fallbacks="default",
    )
    if response.stop_reason == "refusal":
        raise SystemExit(f"the model declined: {getattr(response.stop_details, 'explanation', '')}")
    if response.stop_reason == "max_tokens":
        raise SystemExit("the reply was cut off at max_tokens")
    text = next(block.text for block in response.content if block.type == "text")
    proposals = []
    for item in json.loads(text)["records"]:
        proposal = {key: value for key, value in item.items() if value not in ("", [])}
        proposal.setdefault("slots", [])
        proposals.append(proposal)
    return text, proposals


def main(argv=None):
    parser = argparse.ArgumentParser(description="check FEL proposals and adopt the ones that pass")
    commands = parser.add_subparsers(dest="command", required=True)
    examples = commands.add_parser("examples", help="show reference statements without writing records")
    examples.add_argument("folder")
    examples.add_argument("--source", default="", help="rank references by words in this input")
    add = commands.add_parser("add", help="check and adopt proposals from a JSONL file")
    add.add_argument("folder")
    add.add_argument("proposals")
    add.add_argument("--author", default="fel-gate")
    propose = commands.add_parser("propose", help="have an LLM write FEL for a source, then check and adopt it")
    propose.add_argument("folder")
    source = propose.add_mutually_exclusive_group(required=True)
    source.add_argument("--source")
    source.add_argument("--source-file")
    propose.add_argument("--model", default=DEFAULT_MODEL)
    propose.add_argument("--tries", type=int, default=4)
    propose.add_argument("--author")
    propose.add_argument("--dry-run", action="store_true", help="check but do not write")
    args = parser.parse_args(argv)
    if args.command == "examples":
        gate = Gate(args.folder)
        print(gate.examples(gate.current(), args.source))
        return 0
    if args.command == "add":
        lines = Path(args.proposals).read_text(encoding="utf-8").splitlines()
        adopted, problems = Gate(args.folder, args.author).add([json.loads(line) for line in lines if line.strip()])
    else:
        text = args.source if args.source else Path(args.source_file).read_text(encoding="utf-8")
        adopted, problems = Gate(args.folder, args.author or f"fel-gate:{args.model}").propose(
            text, model=args.model, tries=args.tries, dry_run=args.dry_run)
    for problem in problems:
        print(f"rejected: {problem}")
    if problems:
        gate = Gate(args.folder)
        print(gate.examples(gate.current(), " ".join(problems)))
        return 1
    print(f"adopted {len(adopted)} record(s)" if args.command == "add" or not args.dry_run else f"would adopt {len(adopted)} record(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
