#!/usr/bin/env python3
"""Reference checker for WMFS v0.2 (draft, written by Claude). The spec itself is the world model WMFS_WM/.

Usage:
    wmfs.py check FOLDER [--previous EARLIER_COPY] [--json]
    wmfs.py assumptions FOLDER [ID] [--json]
    wmfs.py changes FOLDER (--previous EARLIER_COPY | --since TIME) [--json]
    wmfs.py evidence FOLDER HYPOTHESIS_ID [--json]
    wmfs.py independent FOLDER ID ID [--json]
    wmfs.py add FOLDER RECORDS_JSONL --author NAME [--file definitions/NAME.jsonl]
    wmfs.py agree FOLDER (ID... | --import NAME) [--withdraw] [--text TEXT]
    wmfs.py archive FOLDER ID... [--into archive/NAME.jsonl]
    wmfs.py import FOLDER SOURCE_FOLDER --name NAME
    wmfs.py release FOLDER HYPOTHESIS_ID --to AGENT
    wmfs.py export FOLDER HYPOTHESIS_ID --to AGENT
    wmfs.py lean FOLDER [--out FILE] [--goal ID] [--all] [--json]
    wmfs.py id RECORD_JSON

Standard library only. Exit status: 0 accepted, 1 rejected, 2 could not run.
"""
import argparse
import hashlib
import json
import os
import pickle
import re
import sys
from collections import Counter, defaultdict
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path

import fel_lean
from fel import CELSIUS, TEMPERATURE, UNITS, VERIFIER, Environment, FLError, check_proof, contradict, input_examples
from fel_lean import LEAN_VERIFIER

UNIT_ALIASES = {
    "m/s": "m_per_s", "km/s": "km_per_s", "m/s^2": "m_per_s2", "m/s²": "m_per_s2",
    "kg*m/s": "kg_m_per_s", "kg/m^3": "kg_per_m3", "kg/m³": "kg_per_m3",
    "J/K": "J_per_K", "J*s": "J_s", "J·s": "J_s",
    "m^2": "m2", "m²": "m2", "cm^2": "cm2", "cm²": "cm2", "mm^2": "mm2", "mm²": "mm2",
    "m^3": "m3", "m³": "m3",
    "µV": "uV", "μV": "uV", "µA": "uA", "μA": "uA", "µm": "um", "μm": "um",
    "µs": "us", "μs": "us", "µF": "uF", "μF": "uF", "µS": "uS", "μS": "uS",
    "µM": "uM", "μM": "uM", "µg": "ug", "μg": "ug", "µJ": "uJ", "μJ": "uJ",
    "µL": "uL", "μL": "uL", "µH": "uH", "μH": "uH", "µT": "uT", "μT": "uT",
    "µmol": "umol", "μmol": "umol",
    "Ω": "ohm", "kΩ": "kohm", "MΩ": "Mohm",
    "%": "percent", "C": CELSIUS, "degC": CELSIUS,
}

FORMAT_VERSION = "0.2"
FORMAT_VERSIONS = ("0.1", "0.2")
IMPORT_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*\Z")
ID_RE = re.compile(r"sha256:[0-9a-f]{64}\Z")
REFERENCE_RE = re.compile(r"sha256:[0-9a-f]{64}(?![0-9a-f])")
TIME_RE = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z\Z")
HEX_RE = re.compile(r"[0-9a-f]{64}\Z")
PROOF_RE = re.compile(r"proofs/([0-9a-f]{64})\.(json|lean)\Z")

# Who proposed the content, as opposed to author, who wrote the record.
ORIGINS = {"owner", "author", "author-approved-by-owner"}
# Optional hypothesis fields that change the status of earlier records without editing them.
STATUS_FIELDS = {"supersedes", "retracts", "archives"}
COMMON = {"id", "kind", "owner", "author", "at", "form", "text"}
FIELDS = {
    "definition": COMMON | {"term", "subkind", "slots", "supersedes"},
    "hypothesis": COMMON | {"from", "checked", "prediction", "evidence"},
    "observation": COMMON | {"link", "link_sha256", "measured", "agreement"},
}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def record_id(record):
    body = {key: value for key, value in record.items() if key != "id"}
    return "sha256:" + hashlib.sha256(canonical(body)).hexdigest()


CODE = [Path(__file__).resolve().parent / name for name in ("wmfs.py", "fel.py", "felmath.py", "fel_lean.py")]


def code_digest():
    """The checker's own source: a result is reused only while the code that produced it is unchanged."""
    digest = hashlib.sha256()
    for path in CODE:
        digest.update(path.read_bytes())
    digest.update(b"lean" if fel_lean.unready() is None else b"no lean")  # Lean being usable changes verdicts
    return digest.hexdigest()


def encode_ast(node):
    if isinstance(node, tuple):
        return [encode_ast(item) for item in node]
    if isinstance(node, Fraction):
        return {"f": [node.numerator, node.denominator]}
    return node


def decode_ast(node):
    if isinstance(node, list):
        return tuple(decode_ast(item) for item in node)
    if isinstance(node, dict):
        return Fraction(*node["f"])
    return node


class Cache:
    """What earlier runs already checked, keyed by content, so an unchanged record is never checked again.

    It lives in the user's own cache folder, not in the world model, because a cache inside a shared folder could
    claim that unchecked records had passed (and the built vocabularies are pickles, which must only come from
    oneself). Every key changes when any part of what it vouches for changes: a line's bytes, the definitions in
    force when a statement was written, or the checker's code. Entries are only appended, so saving costs what
    was new, not the size of the world model.
    """

    def __init__(self, folder):
        self.code = code_digest()
        root = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "wmfs"
        self.dir = root / hashlib.sha256(str(Path(folder).resolve()).encode()).hexdigest()[:16]
        self.enabled = os.environ.get("WMFS_CACHE") != "off"
        self.lines, self.statements, self.proofs, self.result = set(), {}, {}, None
        self.new_lines, self.new_entries = [], []
        if not self.enabled:
            return
        try:
            same_code = (self.dir / "code").read_text() == self.code
        except OSError:
            same_code = False
        if not same_code:
            self.reset()
            return
        try:
            self.lines = set((self.dir / "lines.txt").read_text().split())
        except OSError:
            pass
        try:
            for line in (self.dir / "entries.jsonl").read_text(encoding="utf-8").splitlines():
                try:
                    table, key, value = json.loads(line)
                except ValueError:
                    continue  # a line cut short by a crash
                getattr(self, table)[key] = value
        except OSError:
            pass
        try:
            self.result = json.loads((self.dir / "result.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            self.result = None

    def reset(self):
        self.lines, self.statements, self.proofs, self.result = set(), {}, {}, None
        try:
            if self.dir.is_dir():
                for path in self.dir.iterdir():
                    path.unlink()
            self.dir.mkdir(parents=True, exist_ok=True)
            (self.dir / "code").write_text(self.code)
        except OSError:
            self.enabled = False

    @staticmethod
    def line_digest(kind, line):
        return hashlib.sha256(f"{kind}\0{line}".encode("utf-8")).hexdigest()[:32]

    def add_line(self, digest):
        if digest not in self.lines:
            self.lines.add(digest)
            self.new_lines.append(digest)

    def put(self, table, key, value):
        if getattr(self, table).get(key) != value:
            getattr(self, table)[key] = value
            self.new_entries.append([table, key, value])

    def set_result(self, result):
        self.result = result
        self.new_entries.append(None)  # marks the result as changed

    def environment(self, digest, build):
        """The vocabulary with these definitions in force, built once and then loaded."""
        path = self.dir / f"env-{digest}.pickle"
        if self.enabled:
            try:
                return pickle.loads(path.read_bytes())
            except (OSError, pickle.UnpicklingError, EOFError, AttributeError, ImportError):
                pass
        env = build()
        if self.enabled:
            try:
                staging = path.with_suffix(f".{os.getpid()}")
                staging.write_bytes(pickle.dumps(env, protocol=pickle.HIGHEST_PROTOCOL))
                os.replace(staging, path)
            except (OSError, pickle.PicklingError, RecursionError):
                pass
        return env

    def save(self):
        if not self.enabled or not (self.new_lines or self.new_entries):
            return
        try:
            self.dir.mkdir(parents=True, exist_ok=True)
            if not (self.dir / "code").is_file():
                (self.dir / "code").write_text(self.code)
            if self.new_lines:
                with (self.dir / "lines.txt").open("a") as handle:
                    handle.write("\n".join(self.new_lines) + "\n")
            entries = [entry for entry in self.new_entries if entry is not None]
            if entries:
                with (self.dir / "entries.jsonl").open("a", encoding="utf-8") as handle:
                    handle.writelines(json.dumps(entry, separators=(",", ":")) + "\n" for entry in entries)
            if None in self.new_entries and self.result is not None:
                staging = self.dir / f"result.{os.getpid()}"
                staging.write_text(json.dumps(self.result), encoding="utf-8")
                os.replace(staging, self.dir / "result.json")
            self.new_lines, self.new_entries = [], []
        except OSError:
            pass  # a cache that cannot be written only costs time


def folder_digest(folder):
    """Every file of the world model, so an unchanged folder can reuse its last result."""
    digest = hashlib.sha256()
    folder = Path(folder)
    for path in sorted(p for p in folder.rglob("*") if p.is_file()):
        digest.update(str(path.relative_to(folder)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def import_digest(ids):
    """The version of an import: SHA-256 of its record ids, sorted and joined by newlines."""
    return hashlib.sha256("\n".join(sorted(ids)).encode("utf-8")).hexdigest()


def bound_problems(bound, what):
    """Problems with a {quantity, min, max, unit} range, as used by predictions and regimes."""
    if not isinstance(bound, dict) or set(bound) != {"quantity", "min", "max", "unit"}:
        yield f"{what} must be {{quantity, min, max, unit}}"
        return
    ends = [bound["min"], bound["max"]]
    if all(end is None for end in ends):
        yield f"{what} needs at least one of min and max"
    if any(end is not None and number(end) is None for end in ends):
        yield f"{what} min and max must be numbers or numeric strings"
    if not isinstance(bound["quantity"], str) or not isinstance(bound["unit"], str):
        yield f"{what} quantity and unit must be strings"


def to_si(value, unit, is_spread=False):
    """Convert a Decimal value and unit string into (Fraction_si, dimension), or None if unknown."""
    key = UNIT_ALIASES.get(unit, unit)
    if key == CELSIUS:
        offset = Fraction(0) if is_spread else Fraction(27315, 100)
        return Fraction(value) + offset, TEMPERATURE
    if key in UNITS:
        factor, dim = UNITS[key]
        return Fraction(value) * factor, dim
    return None


def compare(measured, bound):
    """Where a measured value lies against a range: "inside", "outside", or "straddles" when its uncertainty
    reaches across an end. Converts compatible SI/FEL units automatically. None when quantity or dimension differs."""
    if measured is None or measured["quantity"] != bound["quantity"]:
        return None
    m_unit, b_unit = measured["unit"], bound["unit"]
    value, spread = number(measured["value"]), number(measured.get("uncertainty", 0)) or Decimal(0)
    low, high = number(bound["min"]), number(bound["max"])
    if m_unit == b_unit:
        v_low, v_high = Fraction(value - spread), Fraction(value + spread)
        b_low = None if low is None else Fraction(low)
        b_high = None if high is None else Fraction(high)
    else:
        m_val = to_si(value, m_unit, is_spread=False)
        m_spr = to_si(spread, m_unit, is_spread=True)
        b_ref = to_si(Decimal(0), b_unit, is_spread=True)
        if m_val is None or m_spr is None or b_ref is None or m_val[1] != b_ref[1]:
            return None
        v_low, v_high = m_val[0] - m_spr[0], m_val[0] + m_spr[0]
        b_low = None if low is None else to_si(low, b_unit, is_spread=False)[0]
        b_high = None if high is None else to_si(high, b_unit, is_spread=False)[0]
    if (b_low is None or v_low >= b_low) and (b_high is None or v_high <= b_high):
        return "inside"
    if (b_low is not None and v_high < b_low) or (b_high is not None and v_low > b_high):
        return "outside"
    return "straddles"


def has_float(value):
    if isinstance(value, float):
        return True
    if isinstance(value, list):
        return any(has_float(item) for item in value)
    if isinstance(value, dict):
        return any(has_float(item) for item in value.values())
    return False


def number(value):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        return None
    try:
        parsed = Decimal(value)
    except InvalidOperation:
        return None
    return parsed if parsed.is_finite() else None


class Checker:
    def __init__(self, folder, previous=None, extra=None, extra_proofs=None, preparsed=None):
        self.folder = Path(folder)
        self.previous = Path(previous) if previous else None
        self.errors = []
        self.records = {}
        self.active_observations = {}
        self.archived_records = {}
        self.archived_ids = set()
        self.owner = None
        self.format = None
        # Imported definitions: name -> {source, digest} from wmfs.json, and name -> ids found on disk.
        self.imports = {}
        self.imported = defaultdict(set)
        self.from_imports = set()
        self.fel_environments = {}
        self.fel_by_time = {}
        self.superseded = None
        self.agreements = None
        self.fel_statements = {}
        # Records each verified proof actually cites, a subset of its from.
        self.fel_cited = {}
        # Tactic scripts for claims checked by fel-lean-0.1, and whether Lean must run anyway.
        self.lean_proofs = {}
        self.lean_wanted = False
        self.lean_unchecked = {}
        # Lines and proof files to check as if appended to the folder, so the gate can try a batch without copying.
        self.extra = extra or {}
        self.extra_proofs = extra_proofs or {}
        # Each file's lines as (line, record or None, digest), shareable with another checker of the same folder.
        self.parsed = {}
        self.preparsed = preparsed or {}
        self.cache = Cache(self.folder)
        self.env_digests = {}

    def error(self, code, where, message):
        self.errors.append({"code": code, "where": str(where), "message": message})

    def read_lines(self, path, expected_kind):
        found = []
        relative = path.relative_to(self.folder)
        if str(relative) in self.preparsed:
            parsed = self.preparsed[str(relative)]
        else:
            parsed = []
            if path.is_file():
                with path.open(encoding="utf-8", newline="") as handle:
                    for line in handle:
                        try:
                            record = json.loads(line)
                        except ValueError:
                            record = None
                        parsed.append((line, record, self.cache.line_digest(expected_kind, line)))
        self.parsed[str(relative)] = parsed
        extra = []
        for line in self.extra.get(str(relative), []):
            try:
                record = json.loads(line)
            except ValueError:
                record = None
            extra.append((line, record, self.cache.line_digest(expected_kind, line)))
        for number_, (line, record, digest) in enumerate(parsed + extra, 1):
            where = f"{relative}:{number_}"
            if record is None:
                try:
                    json.loads(line)
                except ValueError as exc:
                    self.error("E_JSON", where, f"not valid JSON: {exc}")
                continue
            if digest in self.cache.lines:
                found.append((where, record))  # this exact line passed these checks before
                continue
            if not isinstance(record, dict):
                self.error("E_JSON", where, "not a JSON object")
                continue
            if has_float(record):
                self.error("E_JSON", where, "non-integer number; write it as a string")
                continue
            if record.get("kind") != expected_kind:
                self.error("E_FILE", where, f"expected a {expected_kind} record")
                continue
            if self.check_shape(record, where):
                found.append((where, record))
                self.cache.add_line(digest)
        return found

    def check_shape(self, record, where):
        kind = record["kind"]
        optional = {"uses"} if record.get("form") == "fel" else set()
        if record.get("form") == "fel" and kind == "definition":
            optional.add("lean")
        if kind == "observation":
            optional |= {"intervention", "release", "conditions"}
        if kind == "definition" and record.get("subkind") == "assumption":
            optional.add("regime")
        optional.add("origin")
        if kind == "hypothesis":
            optional |= STATUS_FIELDS
        missing = FIELDS[kind] - record.keys()
        extra = record.keys() - FIELDS[kind] - optional
        if missing or extra:
            self.error("E_FIELDS", where, f"missing {sorted(missing)}, unlisted {sorted(extra)}")
            return False
        problems = list(self.value_problems(record))
        for problem in problems:
            self.error("E_VALUE", where, problem)
        if problems:
            return False
        if record["id"] != record_id(record):
            self.error("E_ID", where, f"id should be {record_id(record)}")
            return False
        return True

    def value_problems(self, record):
        for field in ("owner", "author", "text"):
            if not isinstance(record[field], str) or not record[field]:
                yield f"{field} must be a non-empty string"
        if not isinstance(record["id"], str) or not ID_RE.match(record["id"]):
            yield "id must be sha256: plus 64 lowercase hex digits"
        if not isinstance(record["at"], str) or not TIME_RE.match(record["at"]):
            yield "at must be YYYY-MM-DDTHH:MM:SSZ"
        if record["form"] not in ("fel", "informal"):
            yield "form must be fel or informal"
        if "origin" in record and record["origin"] not in ORIGINS:
            yield f"origin must be one of {sorted(ORIGINS)}"
        if "uses" in record and not (isinstance(record["uses"], list) and all(self.is_id(item) for item in record["uses"])):
            yield "uses must be a list of ids"
        if "intervention" in record and record["intervention"] is not None and (
            not isinstance(record["intervention"], str) or not record["intervention"]
        ):
            yield "intervention must be a non-empty string or null"
        if "conditions" in record and record["conditions"] is not None and (
            not isinstance(record["conditions"], str) or not record["conditions"]
        ):
            yield "conditions must be a non-empty string or null"
        yield from getattr(self, f"{record['kind']}_problems")(record)

    @staticmethod
    def is_id(value):
        return isinstance(value, str) and bool(ID_RE.match(value))

    def definition_problems(self, record):
        if not isinstance(record["term"], str) or not record["term"]:
            yield "term must be a non-empty string"
        if record["subkind"] not in ("word", "axiom", "assumption"):
            yield "subkind must be word, axiom or assumption"
        slots = record["slots"]
        if not isinstance(slots, list) or not all(
            isinstance(slot, dict) and set(slot) == {"name", "type"}
            and all(isinstance(value, str) and value for value in slot.values())
            for slot in slots
        ):
            yield "slots must be a list of {name, type}"
        if record["supersedes"] is not None and not self.is_id(record["supersedes"]):
            yield "supersedes must be an id or null"
        if "regime" in record:
            regime = record["regime"]
            if not (isinstance(regime, list) and regime):
                yield "regime must be a non-empty list of {quantity, min, max, unit}"
            else:
                for bound in regime:
                    yield from bound_problems(bound, "regime bound")
        if "lean" in record and not (isinstance(record["lean"], str) and fel_lean.LEAN_NAME_RE.match(record["lean"])):
            yield "lean must name one Lean constant, such as Real.sqrt"

    def hypothesis_problems(self, record):
        premises = record["from"]
        if not isinstance(premises, list) or not all(self.is_id(item) for item in premises):
            yield "from must be a list of ids"
        checked = record["checked"]
        if checked is not None and not (
            isinstance(checked, dict) and set(checked) == {"verifier", "ref"}
            and all(isinstance(value, str) and value for value in checked.values())
        ):
            yield "checked must be null or {verifier, ref}"
        prediction = record["prediction"]
        if prediction is not None:
            yield from bound_problems(prediction, "prediction")
        evidence = record["evidence"]
        if evidence is not None:
            if not isinstance(evidence, dict) or set(evidence) != {"observation", "hypothesis", "relation", "method"}:
                yield "evidence must be null or {observation, hypothesis, relation, method}"
            else:
                if not self.is_id(evidence["observation"]) or not self.is_id(evidence["hypothesis"]):
                    yield "evidence observation and hypothesis must be ids"
                if evidence["relation"] not in ("supports", "contradicts"):
                    yield "evidence relation must be supports or contradicts"
                if evidence["method"] not in ("computed", "judged"):
                    yield "evidence method must be computed or judged"
        if record.get("supersedes") is not None and not self.is_id(record["supersedes"]):
            yield "supersedes must be an id or null"
        for field in ("retracts", "archives"):
            if field in record and not (isinstance(record[field], list) and record[field] and all(self.is_id(item) for item in record[field])):
                yield f"{field} must be a non-empty list of ids"

    def observation_problems(self, record):
        if record["link"] is not None and (not isinstance(record["link"], str) or not record["link"]):
            yield "link must be a non-empty string or null"
        digest = record["link_sha256"]
        if digest is not None and not (isinstance(digest, str) and HEX_RE.match(digest)):
            yield "link_sha256 must be 64 lowercase hex digits or null"
        if digest is not None and record["link"] is None:
            yield "link_sha256 requires a link"
        measured = record["measured"]
        if measured is not None:
            if not isinstance(measured, dict) or set(measured) not in ({"quantity", "value", "unit"}, {"quantity", "value", "unit", "uncertainty"}):
                yield "measured must be null or {quantity, value, unit}, optionally with uncertainty"
            else:
                if number(measured["value"]) is None:
                    yield "measured value must be a number or numeric string"
                if "uncertainty" in measured and not (number(measured["uncertainty"]) is not None and number(measured["uncertainty"]) >= 0):
                    yield "measured uncertainty must be a non-negative number or numeric string"
                if not isinstance(measured["quantity"], str) or not isinstance(measured["unit"], str):
                    yield "measured quantity and unit must be strings"
        agreement = record["agreement"]
        if agreement is not None:
            if not isinstance(agreement, dict) or set(agreement) not in ({"action", "definition"}, {"action", "import", "digest"}):
                yield "agreement must be null, {action, definition} or {action, import, digest}"
            else:
                if agreement["action"] not in ("agree", "withdraw"):
                    yield "agreement action must be agree or withdraw"
                if "definition" in agreement and not self.is_id(agreement["definition"]):
                    yield "agreement definition must be an id"
                if "import" in agreement and not (
                    isinstance(agreement["import"], str) and IMPORT_NAME_RE.match(agreement["import"])
                    and isinstance(agreement["digest"], str) and HEX_RE.match(agreement["digest"])
                ):
                    yield "agreement import must be an import name and digest 64 lowercase hex digits"
        if "release" in record:
            release = record["release"]
            if not (isinstance(release, dict) and set(release) == {"hypothesis", "to"} and self.is_id(release["hypothesis"])
                    and isinstance(release["to"], str) and release["to"]):
                yield "release must be {hypothesis, to}: a hypothesis id and an agent"

    def load(self):
        manifest = self.folder / "wmfs.json"
        try:
            meta = json.loads(manifest.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            self.error("E_FILE", "wmfs.json", f"missing or invalid: {exc}")
            return False
        if (
            not isinstance(meta, dict)
            or not {"format", "name", "owner"} <= set(meta) <= {"format", "name", "owner", "imports"}
            or meta["format"] not in FORMAT_VERSIONS
            or not all(isinstance(meta[key], str) and meta[key] for key in ("format", "name", "owner"))
        ):
            self.error("E_FILE", "wmfs.json", f"must be format (one of {FORMAT_VERSIONS}), name and owner, and optionally imports")
            return False
        self.owner = meta["owner"]
        self.format = meta["format"]
        if "imports" in meta and self.format == "0.1":
            self.error("E_FILE", "wmfs.json", "imports need format 0.2")
            return False
        if "imports" in meta:
            self.read_imports(meta)

        definition_dir = self.folder / "definitions"
        if not definition_dir.is_dir():
            self.error("E_FILE", "definitions/", "missing")
        for name in ("hypotheses.jsonl", "observations.jsonl", "archived-ids.txt"):
            if not (self.folder / name).is_file():
                self.error("E_FILE", name, "missing")
        if self.errors:
            return False

        paths = set(definition_dir.rglob("*.jsonl")) | {self.folder / name for name in self.extra if name.startswith("definitions/")}
        for path in sorted(paths):
            parts = path.relative_to(definition_dir).parts
            if parts[0] == "imported":
                name = parts[1] if len(parts) > 2 else None
                if name not in self.imports:
                    self.error("E_IMPORT", path.relative_to(self.folder), "not under a folder named by an import in wmfs.json")
                    continue
                located = self.read_lines(path, "definition")
                self.imported[name].update(record["id"] for _, record in located)
                self.add(located, imported=True)
            else:
                self.add(self.read_lines(path, "definition"))
        self.check_import_digests()
        self.add(self.read_lines(self.folder / "hypotheses.jsonl", "hypothesis"))
        observations = self.read_lines(self.folder / "observations.jsonl", "observation")
        self.add(observations)
        self.active_observations = {record["id"]: record for _, record in observations}

        for line in (self.folder / "archived-ids.txt").read_text(encoding="utf-8").splitlines():
            if not self.is_id(line):
                self.error("E_ARCHIVE", "archived-ids.txt", f"not an id: {line!r}")
            elif line in self.archived_ids:
                self.error("E_DUPLICATE", "archived-ids.txt", line)
            else:
                self.archived_ids.add(line)
        for record_id_ in self.archived_ids & self.records.keys():
            self.error("E_ARCHIVE", "archived-ids.txt", f"{record_id_} is also active")

        archive = self.folder / "archive"
        if archive.is_dir():
            for path in sorted(archive.rglob("*.jsonl")):
                for where, record in self.read_lines(path, "observation"):
                    if record["id"] not in self.archived_ids:
                        self.error("E_ARCHIVE", where, "not listed in archived-ids.txt")
                    if record["agreement"] is not None:
                        self.error("E_AGREEMENT", where, "agreement observations cannot be archived")
                    self.archived_records[record["id"]] = record
        return True

    def read_imports(self, meta):
        entries = meta["imports"]
        if not isinstance(entries, list):
            self.error("E_IMPORT", "wmfs.json", "imports must be a list of {name, source, digest}")
            return
        for entry in entries:
            if not (isinstance(entry, dict) and set(entry) == {"name", "source", "digest"}
                    and isinstance(entry["name"], str) and IMPORT_NAME_RE.match(entry["name"])
                    and isinstance(entry["source"], str) and entry["source"]
                    and isinstance(entry["digest"], str) and HEX_RE.match(entry["digest"])):
                self.error("E_IMPORT", "wmfs.json", f"malformed import entry: {entry!r}")
            elif entry["name"] in self.imports:
                self.error("E_IMPORT", "wmfs.json", f"import {entry['name']} is listed twice")
            else:
                self.imports[entry["name"]] = {"source": entry["source"], "digest": entry["digest"]}

    def check_import_digests(self):
        for name, entry in self.imports.items():
            if not (self.folder / "definitions" / "imported" / name).is_dir():
                self.error("E_IMPORT", f"definitions/imported/{name}", "the import's folder is missing")
            elif import_digest(self.imported[name]) != entry["digest"]:
                self.error("E_IMPORT", f"definitions/imported/{name}",
                           f"the imported records do not match the digest in wmfs.json (they give {import_digest(self.imported[name])})")

    def add(self, located, imported=False):
        for where, record in located:
            if record["id"] in self.records:
                # The same record reached through two imports is one record: ids are content hashes.
                if not (imported and record["id"] in self.from_imports and self.records[record["id"]] == record):
                    self.error("E_DUPLICATE", where, record["id"])
                continue
            self.records[record["id"]] = record
            if imported:
                self.from_imports.add(record["id"])
            elif record["owner"] != self.owner and (record["kind"] != "definition" or self.format != "0.1"):
                # In format 0.1 a definition copied from elsewhere could keep its owner anywhere; 0.2 has imports for that.
                self.error("E_OWNER", where, f"owner must be {self.owner}; only imported definitions keep another owner")

    def known(self, record_id_):
        return record_id_ in self.records or record_id_ in self.archived_ids

    def observation(self, record_id_):
        """Return (is_observation, record_or_none) for an id."""
        record = self.records.get(record_id_) or self.archived_records.get(record_id_)
        if record is not None:
            return record["kind"] == "observation", record
        return record_id_ in self.archived_ids, None

    def fel_error(self, where, error):
        self.error("E_FEL", where, f"{error.code}: {error.reason}")
        self.errors[-1]["fel"] = error.as_dict()
        record = self.records.get(where, {})
        examples = input_examples(self.records.values(), record.get("text", ""))
        self.errors[-1]["fel"]["examples"] = examples
        self.errors[-1]["message"] += "\n  Example/reference wording: " + " | ".join(e["text"] for e in examples)

    def active_definitions(self, at, include=None):
        """(lookup, active records, digest) for the FEL definitions in force at a moment."""
        if include is not None and include["id"] not in self.superseded_ids():
            # The usual case: the record is in force anyway, so share the environment of its moment.
            include = None
        lookup = (at, include["id"] if include is not None else None)
        if lookup not in self.env_digests:
            definitions = [r for r in self.records.values() if r["kind"] == "definition" and r["form"] == "fel" and r["at"] <= at]
            replaced = {r["supersedes"] for r in definitions if r["supersedes"]}
            active = [r for r in definitions if r["id"] not in replaced or r is include]
            digest = hashlib.sha256("\n".join(sorted(r["id"] for r in active)).encode()).hexdigest()[:32]
            self.env_digests[lookup] = (active, digest)
        active, digest = self.env_digests[lookup]
        return lookup, active, digest

    def environment_digest(self, at, include=None):
        return self.active_definitions(at, include)[2]

    def fel_environment(self, at, include=None):
        """The FEL definitions in force at a moment: a word means what it meant when written."""
        lookup, active, digest = self.active_definitions(at, include)
        if lookup not in self.fel_by_time:
            if digest not in self.fel_environments:
                self.fel_environments[digest] = self.cache.environment(digest, lambda: Environment(active))
            self.fel_by_time[lookup] = self.fel_environments[digest]
        return self.fel_by_time[lookup]

    def superseded_ids(self):
        if self.superseded is None:
            self.superseded = {r["supersedes"] for r in self.records.values() if r["kind"] == "definition" and r["supersedes"]}
        return self.superseded

    def check_statement(self, record, where):
        key = f"{record['id']} {self.environment_digest(record['at'], record if record['kind'] == 'definition' else None)}"
        cached = self.cache.statements.get(key)
        if cached is not None:
            # Same record, same definitions in force, same checker: the earlier verdict still holds.
            if cached.get("ast") is not None:
                self.fel_statements[record["id"]] = decode_ast(cached["ast"])
            return
        try:
            if record["kind"] == "definition":
                env = self.fel_environment(record["at"], record)
                if record["id"] in env.errors:
                    raise env.errors[record["id"]]
                uses = env.uses.get(record["id"], set())
                if record["id"] in env.axioms:
                    self.fel_statements[record["id"]] = env.axioms[record["id"]]
            else:
                parsed = self.fel_environment(record["at"]).parse(record["text"])
                uses = parsed.uses
                self.fel_statements[record["id"]] = parsed.ast
            if "uses" not in record:
                raise FLError("FEL_USES", "a record with form fel must list uses")
            if set(record["uses"]) != uses:
                listed, resolved = set(record["uses"]), uses
                raise FLError("FEL_USES", f"uses differs from what the words resolve to: extra {sorted(listed - resolved)}, missing {sorted(resolved - listed)}")
        except FLError as error:
            self.fel_error(where, error)
            return
        ast = self.fel_statements.get(record["id"])
        self.cache.put("statements", key, {"ast": encode_ast(ast) if ast is not None else None})

    def read_proof(self, record, where, suffix):
        """The proof file's bytes, or None after recording why it cannot be used."""
        match = PROOF_RE.match(record["checked"]["ref"])
        if not match or match.group(2) != suffix:
            self.fel_error(where, FLError("FEL_PROOF_STEP", f"ref must be proofs/<sha256>.{suffix}"))
            return None
        try:
            ref = record["checked"]["ref"]
            content = self.extra_proofs[ref] if ref in self.extra_proofs else (self.folder / ref).read_bytes()
        except OSError as exc:
            self.fel_error(where, FLError("FEL_PROOF_STEP", f"cannot read the proof: {exc}"))
            return None
        if hashlib.sha256(content).hexdigest() != match.group(1):
            self.fel_error(where, FLError("FEL_PROOF_STEP", "the proof file does not match its hash"))
            return None
        return content

    def check_fel_proof(self, record, where):
        # The id covers the statement, from and the proof file's hash; the digest covers the definitions in force.
        key = f"{record['id']} {self.environment_digest(record['at'])}"
        if key in self.cache.proofs:
            self.fel_cited[record["id"]] = set(self.cache.proofs[key])
            return
        content = self.read_proof(record, where, "json")
        if content is None:
            return
        try:
            proof = json.loads(content)
        except ValueError as exc:
            self.fel_error(where, FLError("FEL_PROOF_STEP", f"cannot read the proof: {exc}"))
            return
        premises = {item: self.fel_statements[item] for item in record["from"] if item in self.fel_statements}
        try:
            check_proof(self.fel_environment(record["at"]), proof, self.fel_statements[record["id"]], premises, set(record["from"]))
        except FLError as error:
            self.fel_error(where, error)
            return
        cited = {step.get("record") for step in proof["steps"]} | {step.get("definition") for step in proof["steps"]}
        self.fel_cited[record["id"]] = cited & set(record["from"])
        self.cache.put("proofs", key, sorted(self.fel_cited[record["id"]]))

    def load_lean_proof(self, record, where):
        content = self.read_proof(record, where, "lean")
        if content is None:
            return
        try:
            text = content.decode("utf-8")
        except UnicodeDecodeError:
            self.fel_error(where, FLError("FEL_PROOF_STEP", "the proof is not UTF-8 text"))
            return
        problem = fel_lean.proof_problem(text)
        if problem:
            self.fel_error(where, FLError("FEL_PROOF_STEP", problem))
            return
        self.lean_proofs[record["id"]] = text

    def check_lean_proofs(self):
        """Compile the folder to Lean once and let Lean's kernel check every fel-lean-0.1 proof."""
        _, result, verdicts = fel_lean.verify(self)
        replaced = {r.get("supersedes") for r in self.records.values() if r["kind"] == "hypothesis"}
        for identifier, verdict in verdicts.items():
            if verdict["ok"]:
                self.fel_cited[identifier] = verdict["cited"]
            elif not result.ran:
                # Not checked is not wrong: the claim stays unverified, like a link with no proof.
                if identifier not in replaced:
                    self.lean_unchecked[identifier] = result.problem
            else:
                self.fel_error(identifier, FLError("FEL_LEAN", verdict["reason"]))
        for identifier in self.lean_proofs.keys() - verdicts.keys():
            self.fel_error(identifier, FLError("FEL_LEAN", "the claim or a record it rests on could not be compiled to Lean"))

    def check_fel(self):
        everything = list(self.records.values()) + list(self.archived_records.values())
        for record in everything:
            if record["form"] == "fel":
                self.check_statement(record, record["id"])
        for record in everything:
            if record["kind"] != "hypothesis" or record["checked"] is None:
                continue
            verifier = record["checked"]["verifier"]
            if verifier not in (VERIFIER, LEAN_VERIFIER):
                continue
            if record["id"] not in self.fel_statements:
                if record["form"] != "fel":
                    self.fel_error(record["id"], FLError("FEL_PROOF_STEP", f"{verifier} can only check a record with form fel"))
            elif verifier == VERIFIER:
                self.check_fel_proof(record, record["id"])
            else:
                self.load_lean_proof(record, record["id"])
        if self.lean_proofs:
            self.check_lean_proofs()

    def check_links(self):
        self.check_fel()
        for record in list(self.records.values()) + list(self.archived_records.values()):
            where = record["id"]
            for reference in REFERENCE_RE.findall(record["text"]):
                if not self.known(reference):
                    self.error("E_REFERENCE", where, f"{reference} does not resolve")
            getattr(self, f"check_{record['kind']}")(record, where)

    def check_definition(self, record, where):
        if record["supersedes"] is None:
            return
        earlier = self.records.get(record["supersedes"])
        if not earlier or earlier["kind"] != "definition" or earlier["term"] != record["term"]:
            self.error("E_SUPERSEDES", where, "must name a definition of the same term")

    def check_hypothesis(self, record, where):
        for premise in record["from"]:
            if not self.known(premise):
                self.error("E_PREMISE", where, f"{premise} does not resolve")
        if record.get("supersedes") is not None:
            earlier = self.records.get(record["supersedes"])
            if not earlier or earlier["kind"] != "hypothesis" or earlier["id"] == record["id"]:
                self.error("E_SUPERSEDES", where, "must name another hypothesis")
        for field in ("retracts", "archives"):
            for target in record.get(field, ()):
                earlier = self.records.get(target)
                if not earlier or earlier["kind"] == "observation" or target == record["id"]:
                    self.error("E_STATUS", where, f"{field} must name other hypotheses or definitions")
        link = record["evidence"]
        if link is None:
            return
        is_observation, observation = self.observation(link["observation"])
        if not is_observation or link["observation"] not in record["from"]:
            self.error("E_EVIDENCE", where, "observation must be an observation listed in from")
            return
        target = self.records.get(link["hypothesis"])
        if not target or target["kind"] != "hypothesis":
            self.error("E_EVIDENCE", where, "target must be a hypothesis")
            return
        if link["method"] == "computed":
            self.check_computed(record, link, target, observation, where)

    def check_computed(self, record, link, target, observation, where):
        prediction = target["prediction"]
        if prediction is None:
            self.error("E_COMPUTED", where, "target has no prediction")
            return
        if observation is None:
            return
        place = compare(observation["measured"], prediction)
        if place is None:
            self.error("E_COMPUTED", where, "observation has no measured value of the same quantity and unit")
        elif place == "straddles":
            self.error("E_COMPUTED", where, "the measurement's uncertainty reaches across an end of the prediction, so the link must be judged")
        elif link["relation"] != ("supports" if place == "inside" else "contradicts"):
            self.error("E_COMPUTED", where, "relation does not match the comparison")

    def check_observation(self, record, where):
        release = record.get("release")
        if release:
            target = self.records.get(release["hypothesis"])
            if not target or target["kind"] != "hypothesis":
                self.error("E_RELEASE", where, "names no known hypothesis")
            if record["author"] != self.owner:
                self.error("E_RELEASE", where, "only the owner can release a hypothesis")
        agreement = record["agreement"]
        if agreement is None:
            return
        if "import" in agreement:
            # An agreement to an earlier version of an import stays valid history; it just adopts nothing now.
            if agreement["import"] not in self.imports:
                self.error("E_AGREEMENT", where, f"names no import listed in wmfs.json: {agreement['import']}")
            return
        target = self.records.get(agreement["definition"])
        if not target or target["kind"] != "definition":
            self.error("E_AGREEMENT", where, "names no known definition")

    def check_history(self):
        for path in sorted(self.previous.rglob("*")):
            relative = path.relative_to(self.previous)
            is_definition = relative.parts[0] == "definitions" and path.suffix == ".jsonl"
            if not (path.is_file() and (is_definition or str(relative) == "hypotheses.jsonl")):
                continue
            current = self.folder / relative
            if not current.is_file() or not current.read_bytes().startswith(path.read_bytes()):
                self.error("E_HISTORY", relative, "earlier contents changed")
        earlier = self.previous / "observations.jsonl"
        if earlier.is_file():
            for line in earlier.read_text(encoding="utf-8").splitlines():
                try:
                    identifier = json.loads(line)["id"]
                except (ValueError, KeyError, TypeError):
                    self.error("E_HISTORY", "observations.jsonl", "earlier copy is not readable")
                    continue
                if not self.known(identifier):
                    self.error("E_HISTORY", "observations.jsonl", f"{identifier} vanished")

    def distances(self):
        """Smallest consistent step distance for each claim, per the spec."""
        claims = defaultdict(list)
        for record in self.records.values():
            if record["kind"] == "hypothesis":
                claims[record["text"]].append(record)
        distance = {}
        changed = True
        while changed:
            changed = False
            for text, derivations in claims.items():
                best = distance.get(text)
                for derivation in derivations:
                    value = self.derivation_distance(derivation, distance)
                    if value is not None and (best is None or value < best):
                        best = value
                if best is not None and best != distance.get(text):
                    distance[text] = best
                    changed = True
        return claims, distance

    def derivation_distance(self, record, distance):
        farthest = None
        for premise in record["from"]:
            target = self.records.get(premise)
            if target is None or target["kind"] == "observation":
                value = 0
            elif target["kind"] == "definition":
                continue
            elif target["text"] in distance:
                value = distance[target["text"]]
            else:
                return None
            farthest = value if farthest is None else max(farthest, value)
        return None if farthest is None else farthest + 1

    def adopted(self, definition):
        """Own definitions are adopted; any other only while the owner's latest word on it, about the definition
        itself or about the current version of an import holding it, is agree."""
        if definition["owner"] == self.owner and definition["author"] == self.owner and definition["id"] not in self.from_imports:
            return True
        agreements = self.latest_agreements()
        candidates = [agreements.get(definition["id"])]
        for name, ids in self.imported.items():
            if definition["id"] in ids:
                candidates.append(agreements.get(("import", name, self.imports[name]["digest"])))
        candidates = [c for c in candidates if c is not None]
        if not candidates:
            return False
        return max(candidates, key=lambda r: r["at"])["agreement"]["action"] == "agree"

    def import_adopted(self, name):
        latest = self.latest_agreements().get(("import", name, self.imports[name]["digest"]))
        return latest is not None and latest["agreement"]["action"] == "agree"

    def latest_agreements(self):
        """The owner's latest agreement observation for each definition and each import version, indexed once."""
        if self.agreements is None:
            self.agreements = {}
            for record in self.active_observations.values():
                agreement = record["agreement"]
                if agreement and record["owner"] == self.owner and record["author"] == self.owner:
                    key = agreement.get("definition") or ("import", agreement["import"], agreement["digest"])
                    latest = self.agreements.get(key)
                    if latest is None or record["at"] >= latest["at"]:
                        self.agreements[key] = record
        return self.agreements

    def on_superseded(self):
        """Count FEL records resting on a superseded definition, directly or through other definitions."""
        records = [r for r in self.records.values() if r["form"] == "fel"]
        replaced = {r["supersedes"] for r in records if r["kind"] == "definition" and r["supersedes"]}
        uses = {r["id"]: set(r.get("uses", ())) for r in records}
        tainted = set(replaced)
        changed = True
        while changed:
            changed = False
            for record in records:
                if record["kind"] == "definition" and record["id"] not in tainted and uses[record["id"]] & tainted:
                    tainted.add(record["id"])
                    changed = True
        return sum(1 for r in records if r["id"] not in replaced and (uses[r["id"]] & tainted or set(r.get("from", ())) & tainted))

    def foundations(self):
        """For each hypothesis: the assumptions it rests on, the other definitions it reasons from (its why),
        and the links in its chain with no verified proof.

        A verified link counts only the premises its proof cites; any other link counts everything in from.
        """
        found = {}

        def visit(identifier):
            if identifier in found:
                return found[identifier]
            record = self.records.get(identifier) or self.archived_records.get(identifier)
            assumptions, reasons, unverified = set(), set(), set()
            if record is not None and record["kind"] == "definition":
                (assumptions if record["subkind"] == "assumption" else reasons).add(identifier)
            elif record is not None and record["kind"] == "hypothesis":
                premises = self.fel_cited.get(identifier)
                if premises is None:
                    unverified.add(identifier)
                    premises = record["from"]
                for premise in premises:
                    more, why, missing = visit(premise)
                    assumptions |= more
                    reasons |= why
                    unverified |= missing
            found[identifier] = assumptions, reasons, unverified
            return found[identifier]

        return {r["id"]: visit(r["id"]) for r in self.records.values() if r["kind"] == "hypothesis"}

    def chain(self, identifier):
        """Every record a record rests on through from, itself included."""
        seen, stack = set(), [identifier]
        while stack:
            current = stack.pop()
            if current in seen:
                continue
            seen.add(current)
            record = self.records.get(current) or self.archived_records.get(current)
            if record is not None and record["kind"] == "hypothesis":
                stack += record["from"]
        return seen

    def chain_observations(self, identifier):
        return [i for i in self.chain(identifier) if self.observation(i)[0] and self.observation(i)[1]]

    def regime_places(self, assumption, observation_ids):
        """Observations, among those given, measured outside (or across an end of) an assumption's regime."""
        outside, unclear = set(), set()
        for bound in assumption.get("regime", ()):
            for identifier in observation_ids:
                is_observation, observation = self.observation(identifier)
                place = is_observation and observation and compare(observation["measured"], bound)
                if place == "outside":
                    outside.add(identifier)
                elif place == "straddles":
                    unclear.add(identifier)
        return outside, unclear

    def leaves(self, identifier):
        """What a claim finally rests on, each leaf declared by its kind, and the bridges between them."""
        record = self.records.get(identifier)
        if record is None:
            return None
        out = {"claim": identifier, "text": record["text"], "axioms": [], "assumptions": [], "words": [],
               "observations": [], "bare_hypotheses": [], "bridges": []}
        for current in sorted(self.chain(identifier)):
            r = self.records.get(current) or self.archived_records.get(current)
            if r is None:
                continue
            if r["kind"] == "definition":
                entry = {"id": current, "term": r["term"], "text": r["text"]}
                if r["subkind"] == "assumption":
                    entry["regime"] = r.get("regime")
                    outside, unclear = self.regime_places(r, self.chain_observations(identifier))
                    entry["observations_outside_regime"] = sorted(outside)
                    entry["observations_across_regime_edge"] = sorted(unclear)
                out[{"axiom": "axioms", "assumption": "assumptions", "word": "words"}[r["subkind"]]].append(entry)
            elif r["kind"] == "observation":
                out["observations"].append({"id": current, "text": r["text"], "link": r["link"], "measured": r["measured"],
                                            "conditions": r.get("conditions"), "intervention": r.get("intervention")})
            elif not r["from"] and r["checked"] is None:
                out["bare_hypotheses"].append({"id": current, "text": r["text"]})
            else:
                verifier = r["checked"] and r["checked"]["verifier"]
                out["bridges"].append({"id": current, "text": r["text"], "from": r["from"],
                                       "checked_by": verifier,
                                       "verified": current in self.fel_cited})
        return out

    def assumption_conflicts(self):
        """Pairs an FEL assumption cannot hold together with: active observations and other assumptions.

        Only cheap clashes are found (a negation, or exact bounds that do not overlap); none is an error,
        because an observation contradicting an assumption says the frame fails here, not that the WM is malformed.
        """
        assumptions = [r["id"] for r in self.records.values()
                       if r["kind"] == "definition" and r["subkind"] == "assumption" and r["id"] in self.fel_statements]
        observations = [i for i in self.active_observations if i in self.fel_statements]
        conflicts = defaultdict(set)
        for assumption in assumptions:
            for other in observations + assumptions:
                if other == assumption:
                    continue
                try:
                    clash = contradict([self.fel_statements[assumption], self.fel_statements[other]])
                except FLError:
                    clash = False
                if clash:
                    conflicts[assumption].add(other)
        return conflicts

    def assumptions(self):
        found = self.foundations()
        conflicts = self.assumption_conflicts()
        tested = {"supports": defaultdict(set), "contradicts": defaultdict(set)}
        for record in self.records.values():
            link = record["kind"] == "hypothesis" and record["evidence"]
            if link and link["hypothesis"] in found:
                for assumption in found[link["hypothesis"]][0]:
                    tested[link["relation"]][assumption].add(link["hypothesis"])
        frames = {}
        for record in self.records.values():
            if record["kind"] != "definition" or record["subkind"] != "assumption":
                continue
            identifier = record["id"]
            frames[identifier] = {
                "text": record["text"],
                "conflicts_with_observations": sorted(c for c in conflicts[identifier] if c in self.active_observations),
                "conflicts_with_assumptions": sorted(c for c in conflicts[identifier] if c not in self.active_observations),
                "contradicted_predictions": sorted(tested["contradicts"][identifier]),
                "supported_predictions": sorted(tested["supports"][identifier]),
                "conclusions": sum(1 for rests_on, _, _ in found.values() if identifier in rests_on),
                "regime": record.get("regime"),
                "observations_outside_regime": sorted(self.regime_places(record, list(self.active_observations))[0]),
            }
        conclusions = {}
        for identifier, (rests_on, reasons, unverified) in found.items():
            clashing = [a for a in rests_on if conflicts[a] & rests_on]
            in_chain = self.chain_observations(identifier)
            outside = set()
            for assumption in rests_on:
                if self.records.get(assumption, {}).get("regime"):
                    outside |= self.regime_places(self.records[assumption], in_chain)[0]
            conclusions[identifier] = {
                "text": self.records[identifier]["text"],
                "rests_on": sorted(rests_on),
                "because_of": sorted(reasons),
                "unverified_links": sorted(unverified),
                "valid_given_assumptions": not unverified,
                "assumptions_clash": bool(clashing),
                "observations_outside_regime": sorted(outside),
            }
        return {"assumptions": frames, "conclusions": conclusions}

    def changes(self, before):
        """What a stretch of work added, given the ids that existed before it: the unit a person reviews.

        Definitions come first, because a changed meaning (of "acceptable", "safe", "good") is a changed value
        and changes the why of every conclusion that reasons from it.
        """
        tracked = self.assumptions()
        added = [r for r in self.records.values() if r["id"] not in before]
        replaced = {r["supersedes"]: r["id"] for r in self.records.values() if r["kind"] == "definition" and r["supersedes"]}
        concerns = []
        meanings = []
        for record in added:
            if record["kind"] != "definition" or record["subkind"] == "assumption":
                continue
            old = self.records.get(record["supersedes"]) if record["supersedes"] else None
            earlier = [c for i, c in tracked["conclusions"].items() if i in before and old and old["id"] in c["because_of"]]
            meanings.append({"id": record["id"], "term": record["term"], "text": record["text"],
                             "replaces": old and old["text"], "earlier_conclusions_affected": len(earlier)})
            if earlier:
                concerns.append({"record": record["id"], "issue": f"changes the meaning of {record['term']!r}, which {len(earlier)} earlier conclusion(s) reason from"})
        frames = []
        for identifier, frame in tracked["assumptions"].items():
            clashes = frame["conflicts_with_observations"] + frame["conflicts_with_assumptions"]
            if identifier not in before:
                frames.append({"id": identifier, **frame})
            new_clashes = clashes if identifier not in before else [c for c in clashes if c not in before]
            if new_clashes:
                concerns.append({"record": identifier, "issue": f"assumption conflicts with {len(new_clashes)} record(s): {', '.join(new_clashes)}"})
        claims = []
        for record in added:
            if record["kind"] != "hypothesis":
                continue
            claim = {"id": record["id"], **tracked["conclusions"][record["id"]],
                     "status": {f: record[f] for f in ("supersedes", "retracts", "archives") if record.get(f)}}
            claims.append(claim)
            if claim["unverified_links"]:
                concerns.append({"record": record["id"], "issue": f"{len(claim['unverified_links'])} unverified link(s)"})
            if claim["assumptions_clash"]:
                concerns.append({"record": record["id"], "issue": "rests on assumptions that conflict with each other"})
            stale = [d for d in claim["because_of"] + claim["rests_on"] if d in replaced]
            if stale:
                concerns.append({"record": record["id"], "issue": f"reasons from {len(stale)} definition(s) that have since been replaced"})
        observations = [{"id": r["id"], "text": r["text"]} for r in added if r["kind"] == "observation"]
        return {"meanings": meanings, "assumptions": frames, "claims": claims, "observations": observations, "concerns": concerns}

    def report(self):
        records = list(self.records.values())
        kinds = Counter(record["kind"] for record in records)
        definitions = [record for record in records if record["kind"] == "definition"]
        hypotheses = [record for record in records if record["kind"] == "hypothesis"]
        observations = list(self.active_observations.values())
        claims, distance = self.distances()
        tracked = self.assumptions()
        frames, conclusions = tracked["assumptions"], tracked["conclusions"]
        predictions = []
        not_recomputable = 0
        for record in hypotheses:
            link = record["evidence"]
            if link is None:
                continue
            _, observation = self.observation(link["observation"])
            if link["method"] == "computed" and observation is None:
                not_recomputable += 1
            target = self.records.get(link["hypothesis"])
            if target and target["prediction"] and observation and target["at"] > observation["at"]:
                predictions.append(target["id"])
        return {
            "owner": self.owner,
            "definitions": kinds["definition"],
            "hypotheses": kinds["hypothesis"],
            "observations_active": kinds["observation"],
            "observations_archived": len(self.archived_ids),
            "informal_statements": sum(1 for record in records if record["form"] == "informal"),
            "proposed_definitions": sum(1 for record in definitions if not self.adopted(record)),
            "claims": len(claims),
            "claims_with_no_distance": len(claims) - len(distance),
            "claim_distance_counts": {str(k): v for k, v in sorted(Counter(distance.values()).items())},
            "imports": len(self.imports),
            "imported_definitions": len(self.from_imports),
            "unadopted_imports": sorted(name for name in self.imports if not self.import_adopted(name)),
            "released_hypotheses": len({r["release"]["hypothesis"] for r in observations if r.get("release")}),
            "derivations_checked": sum(1 for record in hypotheses if record["checked"] is not None),
            "derivations_checked_by_a_verifier_this_checker_cannot_run": sum(
                1 for record in hypotheses if record["checked"] is not None and record["checked"]["verifier"] not in (VERIFIER, LEAN_VERIFIER)),
            "derivations_unchecked": sum(1 for record in hypotheses if record["checked"] is None),
            "links_without_hash": sum(1 for r in observations if r["link"] and r["link_sha256"] is None),
            "computed_links_not_recomputable": not_recomputable,
            "predictions_recorded_after_scoring_observation": len(set(predictions)),
            "records_on_superseded_definitions": self.on_superseded(),
            "assumptions": len(frames),
            "conclusions_resting_on_assumptions": sum(1 for c in conclusions.values() if c["rests_on"]),
            "conclusions_valid_given_assumptions": sum(1 for c in conclusions.values() if c["valid_given_assumptions"]),
            "conclusions_on_clashing_assumptions": sum(1 for c in conclusions.values() if c["assumptions_clash"]),
            "assumptions_conflicting_with_observations": sum(1 for f in frames.values() if f["conflicts_with_observations"]),
            "assumptions_under_contradicted_predictions": sum(1 for f in frames.values() if f["contradicted_predictions"]),
            "conclusions_using_observations_outside_an_assumption_regime": sum(1 for c in conclusions.values() if c["observations_outside_regime"]),
            "hypotheses_resting_on_nothing": sum(1 for r in hypotheses if not r["from"] and r["checked"] is None and r["evidence"] is None),
        }

    def run(self):
        if self.load():
            self.check_links()
            if self.previous:
                self.check_history()
        self.cache.save()
        if self.errors:
            return None
        return self.report()


def show_assumptions(args):
    checker = Checker(args.folder)
    if checker.run() is None:
        for error in checker.errors:
            print(f"{error['code']} {error['where']}: {error['message']}")
        print(f"REJECTED: {len(checker.errors)} error(s)")
        return 1
    tracked = checker.assumptions()
    if args.record:
        found = {kind: rows[args.record] for kind, rows in tracked.items() if args.record in rows}
        if not found:
            print(f"not a hypothesis or assumption: {args.record}", file=sys.stderr)
            return 2
        tracked = found
    if args.json:
        print(json.dumps(tracked, indent=2))
        return 0
    for identifier, row in tracked.get("conclusions", {}).items():
        state = "valid given its assumptions" if row["valid_given_assumptions"] else f"{len(row['unverified_links'])} unverified link(s)"
        print(f"{identifier[:19]} {row['text']}\n    {state}; rests on {len(row['rests_on'])} assumption(s)"
              + ("; THOSE ASSUMPTIONS CLASH" if row["assumptions_clash"] else ""))
        for assumption in row["rests_on"]:
            print(f"      assumes {checker.records[assumption]['text']}")
        for link in row["unverified_links"][:3]:
            print(f"      unverified {link[:19]} {checker.records.get(link, {}).get('text', '')}")
    for identifier, row in tracked.get("assumptions", {}).items():
        print(f"{identifier[:19]} ASSUMPTION {row['text']}\n    used by {row['conclusions']} conclusion(s); "
              f"predictions supported {len(row['supported_predictions'])}, contradicted {len(row['contradicted_predictions'])}")
        for other in row["conflicts_with_observations"] + row["conflicts_with_assumptions"]:
            record = checker.records.get(other) or checker.active_observations.get(other)
            print(f"      conflicts with {record['kind']} {other[:19]}: {record['text']}")
    return 0


def show_changes(args):
    checker = Checker(args.folder)
    if checker.run() is None:
        for error in checker.errors:
            print(f"{error['code']} {error['where']}: {error['message']}")
        print(f"REJECTED: {len(checker.errors)} error(s)")
        return 1
    if args.previous:
        earlier = Checker(args.previous)
        if not Path(args.previous).is_dir() or not earlier.load():
            print(f"cannot read the earlier copy: {args.previous}", file=sys.stderr)
            return 2
        before = set(earlier.records)
    elif not TIME_RE.match(args.since):
        print("--since must look like 2026-11-11T00:00:00Z", file=sys.stderr)
        return 2
    else:
        before = {i for i, r in checker.records.items() if r["at"] < args.since}
    changed = checker.changes(before)
    if args.json:
        print(json.dumps(changed, indent=2))
        return 0
    text = lambda identifier: checker.records[identifier]["text"]
    counts = ", ".join(f"{len(changed[k])} {k}" for k in ("meanings", "assumptions", "claims", "observations"))
    print(f"Changes: {counts}")
    if changed["meanings"]:
        print("\nMEANINGS (what words, goals and values now mean)")
        for row in changed["meanings"]:
            if row["replaces"]:
                print(f"  changed {row['term']}: {row['text']}\n          was: {row['replaces']}")
            else:
                print(f"  new     {row['term']}: {row['text']}")
    if changed["assumptions"]:
        print("\nASSUMPTIONS")
        for row in changed["assumptions"]:
            print(f"  {row['text']}")
    if changed["claims"]:
        print("\nCLAIMS")
        for row in changed["claims"]:
            print(f"  {row['text']}")
            print(f"    {'verified' if row['valid_given_assumptions'] else 'NOT fully verified'}")
            for reason in row["because_of"]:
                print(f"    because {text(reason)}")
            for assumption in row["rests_on"]:
                print(f"    assumes {text(assumption)}")
            for field, value in row["status"].items():
                for target in value if isinstance(value, list) else [value]:
                    print(f"    {field} {text(target)}")
    if changed["observations"]:
        print("\nOBSERVATIONS")
        for row in changed["observations"]:
            print(f"  {row['text']}")
    print("\nNEEDS REVIEW" if changed["concerns"] else "\nNothing flagged.")
    for concern in changed["concerns"]:
        print(f"  - {text(concern['record'])}\n    {concern['issue']}")
    return 0


def show_lean(args):
    checker = Checker(args.folder)
    if checker.run() is None:
        for error in checker.errors:
            print(f"{error['code']} {error['where']}: {error['message']}")
        print(f"REJECTED: {len(checker.errors)} error(s)")
        return 1
    if args.goal:
        record = checker.records.get(args.goal)
        world = fel_lean.World(checker, roots={args.goal})
        if not record or record["kind"] != "hypothesis" or args.goal not in world.props:
            print(f"not a hypothesis that compiles to Lean: {args.goal}", file=sys.stderr)
            return 2
        print(world.goal(record))
        return 0
    checker.lean_wanted = True
    conflicts = sorted((a, other) for a, others in checker.assumption_conflicts().items() for other in others)
    world, result, verdicts = fel_lean.verify(checker, conflicts, everything=args.all, force=True)
    if args.out:
        Path(args.out).write_text(world.source, encoding="utf-8")
    proved = sorted(name for name in world.conflicts if fel_lean.proved(result, name))
    summary = {
        "lean_ran": result.ran,
        "problem": result.problem,
        "records_compiled": len(world.names),
        "not_compiled": world.skipped,
        "lean_errors": {str(k): v for k, v in result.errors.items()},
        "proofs_checked": {k: v["ok"] for k, v in verdicts.items()},
        "conflicts_proved": [world.conflicts[name] for name in proved],
        "conflicts_not_proved": [world.conflicts[name] for name in world.conflicts if name not in proved],
    }
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(f"compiled {summary['records_compiled']} record(s) to Lean" + (f", wrote {args.out}" if args.out else ""))
        if not result.ran:
            print(f"Lean did not run: {result.problem}")
        for identifier, reason in world.skipped.items():
            print(f"  not compiled {identifier[:19]}: {reason}")
        for identifier, messages in result.errors.items():
            print(f"  Lean error at {str(identifier)[:19]}: {messages[0][:300]}")
        for identifier, verdict in verdicts.items():
            print(f"  proof {identifier[:19]}: {'checked by Lean' if verdict['ok'] else 'FAILED: ' + verdict['reason'][:300]}")
        for first, second in summary["conflicts_proved"]:
            print(f"  conflict proved in Lean: {first[:19]} and {second[:19]} cannot both hold")
    ok = result.ran and not result.errors and all(v["ok"] for v in verdicts.values())
    print("LEAN OK" if ok else "LEAN FAILED") if not args.json else None
    return 0 if ok else 1


def accepted(folder):
    """A checker that has read and accepted the folder, or None after printing why not."""
    checker = Checker(folder)
    if checker.run() is None:
        for error in checker.errors:
            print(f"{error['code']} {error['where']}: {error['message']}")
        print(f"REJECTED: {len(checker.errors)} error(s)")
        return None
    return checker


def evidence_for(checker, identifier):
    """Every evidence link about a hypothesis, supporting and contrary, archived observations listed by id."""
    links = []
    for record in checker.records.values():
        link = record["kind"] == "hypothesis" and record["evidence"]
        if link and link["hypothesis"] == identifier:
            _, observation = checker.observation(link["observation"])
            links.append({"link": record["id"], "relation": link["relation"], "method": link["method"],
                          "observation": link["observation"], "archived": link["observation"] in checker.archived_ids,
                          "observation_text": observation["text"] if observation else None, "text": record["text"]})
    return sorted(links, key=lambda row: (row["relation"], row["link"]))


def observations_under(checker, identifier, seen=None):
    """The observations a record rests on through from, at any depth."""
    seen = set() if seen is None else seen
    if identifier in seen:
        return set()
    seen.add(identifier)
    is_observation, _ = checker.observation(identifier)
    if is_observation:
        return {identifier}
    record = checker.records.get(identifier)
    if record is None or record["kind"] != "hypothesis":
        return set()
    found = set()
    for premise in record["from"]:
        found |= observations_under(checker, premise, seen)
    return found


def show_evidence(args):
    checker = accepted(args.folder)
    if checker is None:
        return 1
    record = checker.records.get(args.record)
    if not record or record["kind"] != "hypothesis":
        print(f"not a hypothesis: {args.record}", file=sys.stderr)
        return 2
    links = evidence_for(checker, args.record)
    if args.json:
        print(json.dumps({"hypothesis": args.record, "text": record["text"], "evidence": links}, indent=2))
        return 0
    print(record["text"])
    for row in links:
        seen = "archived observation" if row["archived"] else (row["observation_text"] or "")
        print(f"  {row['relation']} ({row['method']}) {row['observation'][:19]} {seen}")
    print(f"{sum(r['relation'] == 'supports' for r in links)} supporting, {sum(r['relation'] == 'contradicts' for r in links)} contradicting")
    return 0


def show_leaves(args):
    checker = accepted(args.folder)
    if checker is None:
        return 1
    found = checker.leaves(args.record)
    if found is None or checker.records[args.record]["kind"] != "hypothesis":
        print(f"not a hypothesis: {args.record}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(found, indent=2, ensure_ascii=False))
        return 0
    print(found["text"])
    labels = [("axioms", "Axioms (chosen, checked only for consistency)"),
              ("assumptions", "Assumptions (frames chosen to reason inside)"),
              ("words", "Word definitions"),
              ("observations", "Observations (measured, revisable)"),
              ("bare_hypotheses", "Bare hypotheses (no premises and no proof: declare what they are)"),
              ("bridges", "Bridges (derivations joining them)")]
    for key, title in labels:
        if not found[key]:
            continue
        print(f"\n{title}:")
        for row in found[key]:
            line = f"  {row['id'][:19]} {row.get('term') or ''} {row['text']}".replace("  ", " ", 1)
            if key == "assumptions" and row["regime"]:
                line += "  [regime: " + "; ".join(f"{b['min']} <= {b['quantity']} <= {b['max']} {b['unit']}" for b in row["regime"]) + "]"
                if row["observations_outside_regime"]:
                    line += f"  OUTSIDE REGIME: {', '.join(i[:19] for i in row['observations_outside_regime'])}"
            if key == "observations":
                m = row["measured"]
                if m:
                    line += f"  [{m['quantity']} = {m['value']}{' ± ' + str(m['uncertainty']) if 'uncertainty' in m else ''} {m['unit']}]"
                if row["conditions"]:
                    line += f"  [conditions: {row['conditions']}]"
            if key == "bridges":
                line += f"  [{'verified by ' + row['checked_by'] if row['verified'] else ('claims ' + row['checked_by'] + ', not verified here' if row['checked_by'] else 'unchecked')}]"
            print(line)
    return 0


def show_independent(args):
    checker = accepted(args.folder)
    if checker is None:
        return 1
    for identifier in args.records:
        if identifier not in checker.records:
            print(f"unknown record: {identifier}", file=sys.stderr)
            return 2
    first, second = (observations_under(checker, i) for i in args.records)
    shared = sorted(first & second)
    if args.json:
        print(json.dumps({"independent": not shared, "shared_observations": shared}, indent=2))
    else:
        print("independent: they rest on no observation in common" if not shared
              else f"not independent: {len(shared)} observation(s) in common")
        for identifier in shared:
            _, observation = checker.observation(identifier)
            print(f"  {identifier[:19]} {observation['text'] if observation else '(archived)'}")
    return 0


def read_jsonl(path):
    return [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]


def append(folder, proposals, author, definitions_file=None):
    """Check short records and append them without adopting anything; returns (records, problems)."""
    import gate  # gate imports this module, so import it only when needed
    options = {"definitions_file": definitions_file} if definitions_file else {}
    return gate.Gate(folder, author, adopt=False, **options).add(proposals)


def run_add(args):
    if args.file and not (args.file.startswith("definitions/") and args.file.endswith(".jsonl")
                          and not args.file.startswith("definitions/imported/") and ".." not in args.file):
        print("--file must be definitions/NAME.jsonl, outside definitions/imported/", file=sys.stderr)
        return 2
    records, problems = append(args.folder, read_jsonl(args.records), args.author, args.file)
    for problem in problems:
        print(f"rejected: {problem}")
    if problems:
        return 1
    for record in records:
        print(f"added {record['kind']} {record['id']}")
    return 0


def owner_of(folder):
    return json.loads((Path(folder) / "wmfs.json").read_text(encoding="utf-8"))["owner"]


def run_agree(args):
    """Written as the owner: only the owner's own agreement adopts a definition, so run this only as the owner."""
    checker = accepted(args.folder)
    if checker is None:
        return 1
    action = "withdraw" if args.withdraw else "agree"
    proposals = []
    if args.import_name:
        if args.import_name not in checker.imports:
            print(f"no import named {args.import_name} in wmfs.json", file=sys.stderr)
            return 2
        digest = checker.imports[args.import_name]["digest"]
        proposals.append({"kind": "observation", "form": "informal",
                          "text": args.text or f"{checker.owner} said {action} to import {args.import_name} at version {digest[:12]}.",
                          "agreement": {"action": action, "import": args.import_name, "digest": digest}})
    for identifier in args.records:
        target = checker.records.get(identifier)
        if not target or target["kind"] != "definition":
            print(f"not a definition: {identifier}", file=sys.stderr)
            return 2
        proposals.append({"kind": "observation", "form": "informal",
                          "text": args.text or f"{checker.owner} said {action} to the definition of {target['term']}.",
                          "agreement": {"action": action, "definition": identifier}})
    if not proposals:
        print("name definitions or --import NAME", file=sys.stderr)
        return 2
    import gate
    g = gate.Gate(args.folder, checker.owner, adopt=False)
    # Agreements are not a field proposals may set, so they are completed here and then checked like any batch.
    at = gate.now()
    records = []
    for proposal in proposals:
        record = {"kind": "observation", "owner": checker.owner, "author": checker.owner, "at": at, "form": "informal",
                  "text": proposal["text"], "link": None, "link_sha256": None, "measured": None, "agreement": proposal["agreement"]}
        record["id"] = record_id(record)
        records.append(record)
    problems = g.trial(records, {}, checker.parsed)
    for problem in problems:
        print(f"rejected: {problem}")
    if problems:
        return 1
    g.write(g.folder, records, {})
    for record in records:
        print(f"{action} {record['id']}")
    return 0


def run_archive(args):
    """Move observations to archive/: the one operation that removes a line from a file."""
    checker = accepted(args.folder)
    if checker is None:
        return 1
    folder = Path(args.folder)
    targets = set(args.records)
    for identifier in targets:
        record = checker.active_observations.get(identifier)
        if record is None:
            print(f"not an active observation: {identifier}", file=sys.stderr)
            return 2
        if record["agreement"] is not None:
            print(f"agreement observations cannot be archived: {identifier}", file=sys.stderr)
            return 2
    into = folder / (args.into or f"archive/{datetime_now()[:10]}.jsonl")
    if into.parent != folder / "archive" or into.suffix != ".jsonl":
        print("--into must be archive/NAME.jsonl", file=sys.stderr)
        return 2
    lines = (folder / "observations.jsonl").read_text(encoding="utf-8").splitlines(keepends=True)
    moving = [line for line in lines if line.strip() and json.loads(line)["id"] in targets]
    keeping = [line for line in lines if line not in moving]
    into.parent.mkdir(exist_ok=True)
    # Copy first, then list, then remove: a crash part-way leaves a copy and never loses the observation.
    with into.open("a", encoding="utf-8") as handle:
        handle.writelines(moving)
    with (folder / "archived-ids.txt").open("a", encoding="utf-8") as handle:
        handle.writelines(json.loads(line)["id"] + "\n" for line in moving)
    staging = folder / "observations.jsonl.archiving"
    staging.write_text("".join(keeping), encoding="utf-8")
    os.replace(staging, folder / "observations.jsonl")
    print(f"archived {len(moving)} observation(s) into {into.relative_to(folder)}")
    return 0


def datetime_now():
    import datetime
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def run_import(args):
    """Copy another world model's definitions, unchanged, into definitions/imported/NAME/ and pin their version."""
    if not IMPORT_NAME_RE.match(args.name):
        print("the import name may use letters, digits, _, . and -", file=sys.stderr)
        return 2
    source = Path(args.source)
    if accepted(source) is None:
        print(f"the source does not check, so it was not imported: {source}", file=sys.stderr)
        return 1
    if accepted(args.folder) is None:
        return 1
    folder = Path(args.folder)
    target = folder / "definitions" / "imported" / args.name
    copies = {}
    for path in sorted((source / "definitions").rglob("*.jsonl")):
        relative = path.relative_to(source / "definitions")
        content = path.read_bytes()
        existing = target / relative
        if existing.is_file() and not content.startswith(existing.read_bytes()):
            print(f"the source's {relative} no longer begins with what was imported before; imports are append-only too", file=sys.stderr)
            return 1
        copies[existing] = content
    ids = set()
    for content in copies.values():
        ids.update(json.loads(line)["id"] for line in content.decode("utf-8").splitlines() if line.strip())
    manifest_path = folder / "wmfs.json"
    meta = json.loads(manifest_path.read_text(encoding="utf-8"))
    entry = {"name": args.name, "source": args.as_source or str(source), "digest": import_digest(ids)}
    meta["format"] = FORMAT_VERSION
    meta["imports"] = [e for e in meta.get("imports", []) if e["name"] != args.name] + [entry]
    for path, content in copies.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    staging = manifest_path.with_suffix(".importing")
    staging.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    os.replace(staging, manifest_path)
    if accepted(args.folder) is None:
        print("the world model does not check with this import; see the errors above", file=sys.stderr)
        return 1
    print(f"imported {len(ids)} definition(s) as {args.name}, version {entry['digest'][:12]}; "
          f"adopt them with: wmfs.py agree {args.folder} --import {args.name}")
    return 0


def run_release(args):
    """Written as the owner: lets one hypothesis's statement, not its premises, be exported to one agent."""
    checker = accepted(args.folder)
    if checker is None:
        return 1
    record = checker.records.get(args.record)
    if not record or record["kind"] != "hypothesis":
        print(f"not a hypothesis: {args.record}", file=sys.stderr)
        return 2
    import gate
    records, problems = gate.Gate(args.folder, checker.owner, adopt=False).add([{
        "kind": "observation", "form": "informal",
        "text": f"{checker.owner} released a hypothesis to {args.to}: {record['text']}",
        "release": {"hypothesis": args.record, "to": args.to}}])
    for problem in problems:
        print(f"rejected: {problem}")
    if problems:
        return 1
    print(f"released {args.record} to {args.to} ({records[0]['id']})")
    return 0


def run_export(args):
    """A released hypothesis as testimony for another agent: the statement and who holds it, never its premises."""
    checker = accepted(args.folder)
    if checker is None:
        return 1
    record = checker.records.get(args.record)
    if not record or record["kind"] != "hypothesis":
        print(f"not a hypothesis: {args.record}", file=sys.stderr)
        return 2
    released = [r for r in checker.active_observations.values()
                if r.get("release") == {"hypothesis": args.record, "to": args.to} and r["author"] == checker.owner]
    if not released:
        print(f"refused: {args.record} has not been released to {args.to}; the owner can run: wmfs.py release", file=sys.stderr)
        return 1
    export = {"wmfs_export": FORMAT_VERSION, "owner": checker.owner, "to": args.to, "hypothesis": args.record,
              "form": record["form"], "text": record["text"], "released": max(r["at"] for r in released)}
    if record["form"] == "fel":
        export["uses"] = record.get("uses", [])  # definition versions, which are shared anyway, so the reader can resolve words
    print(json.dumps(export, indent=2, ensure_ascii=False))
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description="WMFS v0.2 reference checker and tools")
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("check")
    check.add_argument("folder")
    check.add_argument("--previous")
    check.add_argument("--json", action="store_true")
    tracked = commands.add_parser("assumptions", help="what each conclusion rests on, and how each assumption fares")
    tracked.add_argument("folder")
    tracked.add_argument("record", nargs="?", help="show one hypothesis or assumption")
    tracked.add_argument("--json", action="store_true")
    changed = commands.add_parser("changes", help="what a task added, with each claim's why, for review")
    changed.add_argument("folder")
    since = changed.add_mutually_exclusive_group(required=True)
    since.add_argument("--previous", help="a copy of the folder from before the task")
    since.add_argument("--since", help="records at or after this time (YYYY-MM-DDTHH:MM:SSZ)")
    changed.add_argument("--json", action="store_true")
    lean = commands.add_parser("lean", help="compile the FEL records to Lean 4 and check them with Lean")
    lean.add_argument("folder")
    lean.add_argument("--out", help="also write the Lean source to this file")
    lean.add_argument("--goal", metavar="ID", help="print the theorem a Lean proof of this hypothesis must prove")
    lean.add_argument("--all", action="store_true", help="compile every FEL record, not only what proofs and conflicts need")
    lean.add_argument("--json", action="store_true")
    code = commands.add_parser("code", help="emit or verify software specs from FEL (interchangeable lean / bend backends)")
    code.add_argument("folder")
    code.add_argument("--backend", choices=["lean", "bend", "both"], default="lean")
    code.add_argument("--out", help="write generated spec (or scaffold) to this file")
    code.add_argument("--out-dir", help="write generated spec file(s) into this directory")
    code.add_argument("--scaffold", action="store_true", help="also/instead emit starter Impl.lean / PROOF.bend")
    code.add_argument("--verify", metavar="IMPL", help="mechanically verify an implementation/proof file against the FEL spec")
    code.add_argument("--spec-file", metavar="SPEC", help="also verify this generated Spec.lean / LAWS.bend was not tampered with")
    code.add_argument("--canonical", action="store_true", help="canonicalize FEL laws/predicates (minimal units + alpha-normalized binders) before emitting")
    code.add_argument("--json", action="store_true")
    evidence = commands.add_parser("evidence", help="every evidence link for a hypothesis, supporting and contrary")
    evidence.add_argument("folder")
    evidence.add_argument("record")
    evidence.add_argument("--json", action="store_true")
    leaves = commands.add_parser("leaves", help="what a claim finally rests on, each leaf by kind, and the derivations joining them")
    leaves.add_argument("folder")
    leaves.add_argument("record")
    leaves.add_argument("--json", action="store_true")
    independent = commands.add_parser("independent", help="whether two records rest on no observation in common")
    independent.add_argument("folder")
    independent.add_argument("records", nargs=2)
    independent.add_argument("--json", action="store_true")
    add = commands.add_parser("add", help="check short records and append them, adopting nothing")
    add.add_argument("folder")
    add.add_argument("records", help="JSONL of short records; #N names record N of the same file")
    add.add_argument("--author", required=True)
    add.add_argument("--file", help="definitions file to append to (default definitions/gate.jsonl)")
    agree = commands.add_parser("agree", help="the owner agrees to (or withdraws from) definitions or an import")
    agree.add_argument("folder")
    agree.add_argument("records", nargs="*")
    agree.add_argument("--import", dest="import_name")
    agree.add_argument("--withdraw", action="store_true")
    agree.add_argument("--text")
    archive = commands.add_parser("archive", help="move observations out to archive/")
    archive.add_argument("folder")
    archive.add_argument("records", nargs="+")
    archive.add_argument("--into", help="archive/NAME.jsonl (default: today's date)")
    importing = commands.add_parser("import", help="copy another world model's definitions in, pinned by digest")
    importing.add_argument("folder")
    importing.add_argument("source")
    importing.add_argument("--name", required=True)
    importing.add_argument("--as-source", help="what to record as the source (default: the path given)")
    release = commands.add_parser("release", help="the owner lets one hypothesis be exported to one agent")
    release.add_argument("folder")
    release.add_argument("record")
    release.add_argument("--to", required=True)
    export = commands.add_parser("export", help="print a released hypothesis as testimony, without its premises")
    export.add_argument("folder")
    export.add_argument("record")
    export.add_argument("--to", required=True)
    identify = commands.add_parser("id")
    identify.add_argument("record", help="a record as JSON, with or without id")
    desk = commands.add_parser("desk", help="list open tasks for humans and AI agents (Left-to-Solve problem desk)")
    desk.add_argument("folder")
    desk.add_argument("--domain", help="filter by domain (math, physics, computer_science, neuroscience, general)")
    desk.add_argument("--kind", dest="task_kind", help="filter by task kind")
    desk.add_argument("--json", action="store_true")
    desk.add_argument("--md", action="store_true")
    desk.add_argument("--html", metavar="FILE", help="write a standalone interactive HTML problem desk")
    metrics = commands.add_parser("metrics", help="coverage, verification, compression-hub and contributor metrics")
    metrics.add_argument("folder")
    metrics.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    if args.command == "id":
        print(record_id(json.loads(args.record)))
        return 0

    if not Path(args.folder).is_dir():
        print(f"not a folder: {args.folder}", file=sys.stderr)
        return 2
    if args.command == "desk":
        import wmfs_desk
        return wmfs_desk.show_desk(args)
    if args.command == "metrics":
        import wmfs_desk
        return wmfs_desk.show_metrics(args)
    if args.command == "assumptions":
        return show_assumptions(args)
    if args.command == "changes":
        return show_changes(args)
    if args.command == "lean":
        return show_lean(args)
    if args.command == "code":
        import fel_code
        checker = Checker(args.folder)
        if checker.run() is None:
            for error in checker.errors:
                print(f"{error['code']} {error['where']}: {error['message']}", file=sys.stderr)
            return 1
        return fel_code.run_cli(args, checker)
    runners = {"leaves": show_leaves, "evidence": show_evidence, "independent": show_independent, "add": run_add, "agree": run_agree,
               "archive": run_archive, "import": run_import, "release": run_release, "export": run_export}
    if args.command in runners:
        return runners[args.command](args)
    if args.previous and not Path(args.previous).is_dir():
        print(f"not a folder: {args.previous}", file=sys.stderr)
        return 2
    checker = Checker(args.folder, args.previous)
    fingerprint = None if args.previous else folder_digest(args.folder)
    cached = checker.cache.result
    if fingerprint and isinstance(cached, dict) and cached.get("folder") == fingerprint:
        # Nothing in the folder or the checker changed since it was accepted: nothing to check again.
        report, checker.lean_unchecked = cached["report"], cached["lean_unchecked"]
    else:
        report = checker.run()
        if report is not None and fingerprint:
            checker.cache.set_result({"folder": fingerprint, "report": report, "lean_unchecked": checker.lean_unchecked})
            checker.cache.save()
    if args.json:
        print(json.dumps({"accepted": report is not None, "errors": checker.errors, "report": report,
                          "lean_unchecked": sorted(checker.lean_unchecked)}, indent=2))
    elif report is None:
        for error in checker.errors:
            print(f"{error['code']} {error['where']}: {error['message']}")
        print(f"REJECTED: {len(checker.errors)} error(s)")
    else:
        for key, value in report.items():
            print(f"{key}: {value}")
        if checker.lean_unchecked:
            print(f"not checked by Lean: {len(checker.lean_unchecked)} claim(s), counted as unverified. "
                  f"{next(iter(checker.lean_unchecked.values()))}")
        print("ACCEPTED")
    return 0 if report is not None else 1


if __name__ == "__main__":
    sys.exit(main())
