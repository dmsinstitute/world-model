#!/usr/bin/env python3
"""Reference verifier for FEL v0.1 (draft, written by Claude).

Usage:
    fel.py check DEFINITIONS_JSONL "A statement."

Standard library only. Exit status: 0 accepted, 1 rejected, 2 could not run.
Checks that a statement is well-formed and that a proof follows from its
premises. It never decides whether a statement is true.
"""
import argparse
import difflib
import json
import re
import sys
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import felmath

VERIFIER = "fel-0.1"
TOKEN_RE = re.compile(r"\s*(sha256:[0-9a-f]{64}|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|°C|[A-Za-z_][A-Za-z0-9_]*|[(),.])")
REFERENCE_RE = re.compile(r"sha256:[0-9a-f]{64}\Z")
NUMBER_RE = re.compile(r"-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?\Z")
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
VARIABLE_RE = re.compile(r"[A-Z][A-Z0-9]*\Z")

PRONOUNS = {"it", "its", "they", "them", "their", "he", "she", "him", "her", "this", "that", "these", "those"}
KEYWORDS = {"a", "an", "the", "named", "not", "and", "or", "if", "then", "every", "some", "no", "is", "at", "least", "most",
            "greater", "less", "than", "between", "plus", "minus", "sum", "difference", "product", "quotient", "of"}
ARITHMETIC = {"sum": "add", "difference": "sub", "product": "mul", "quotient": "div"}

# Dimension vectors: kg, m, s, A, K, mol, bit.
NONE = (0, 0, 0, 0, 0, 0, 0)
MASS = (1, 0, 0, 0, 0, 0, 0)
LENGTH = (0, 1, 0, 0, 0, 0, 0)
TIME = (0, 0, 1, 0, 0, 0, 0)
CURRENT = (0, 0, 0, 1, 0, 0, 0)
TEMPERATURE = (0, 0, 0, 0, 1, 0, 0)
AMOUNT = (0, 0, 0, 0, 0, 1, 0)
INFORMATION = (0, 0, 0, 0, 0, 0, 1)
AREA = (0, 2, 0, 0, 0, 0, 0)
VOLUME = (0, 3, 0, 0, 0, 0, 0)
VELOCITY = (0, 1, -1, 0, 0, 0, 0)
ACCELERATION = (0, 1, -2, 0, 0, 0, 0)
MOMENTUM = (1, 1, -1, 0, 0, 0, 0)
FORCE = (1, 1, -2, 0, 0, 0, 0)
PRESSURE = (1, -1, -2, 0, 0, 0, 0)
DENSITY = (1, -3, 0, 0, 0, 0, 0)
ENERGY = (1, 2, -2, 0, 0, 0, 0)
POWER = (1, 2, -3, 0, 0, 0, 0)
ACTION = (1, 2, -1, 0, 0, 0, 0)
ENTROPY = (1, 2, -2, 0, -1, 0, 0)
VOLTAGE = (1, 2, -3, -1, 0, 0, 0)
CHARGE = (0, 0, 1, 1, 0, 0, 0)
RESISTANCE = (1, 2, -3, -2, 0, 0, 0)
CONDUCTANCE = (-1, -2, 3, 2, 0, 0, 0)
CAPACITANCE = (-1, -2, 4, 2, 0, 0, 0)
INDUCTANCE = (1, 2, -2, -2, 0, 0, 0)
MAGNETIC_FLUX = (1, 2, -2, -1, 0, 0, 0)
MAGNETIC_FIELD = (1, 0, -2, -1, 0, 0, 0)
FREQUENCY = (0, 0, -1, 0, 0, 0, 0)
CONCENTRATION = (0, -3, 0, 0, 0, 1, 0)
INFORMATION_RATE = (0, 0, -1, 0, 0, 0, 1)
DIMENSIONS = {
    "mass": MASS, "length": LENGTH, "time": TIME, "current": CURRENT, "temperature": TEMPERATURE,
    "amount": AMOUNT, "information": INFORMATION, "area": AREA, "volume": VOLUME,
    "velocity": VELOCITY, "acceleration": ACCELERATION, "momentum": MOMENTUM,
    "force": FORCE, "pressure": PRESSURE, "density": DENSITY,
    "energy": ENERGY, "power": POWER, "action": ACTION, "entropy": ENTROPY,
    "voltage": VOLTAGE, "charge": CHARGE, "resistance": RESISTANCE,
    "conductance": CONDUCTANCE, "capacitance": CAPACITANCE, "inductance": INDUCTANCE,
    "magnetic_flux": MAGNETIC_FLUX, "magnetic_field": MAGNETIC_FIELD,
    "frequency": FREQUENCY, "concentration": CONCENTRATION,
    "information_rate": INFORMATION_RATE, "torque": ENERGY, "ratio": NONE,
}
UNITS = {
    # Mass
    "ng": (Fraction(1, 10 ** 12), MASS), "ug": (Fraction(1, 10 ** 9), MASS), "mg": (Fraction(1, 10 ** 6), MASS),
    "g": (Fraction(1, 1000), MASS), "kg": (Fraction(1), MASS),
    # Length, area, volume
    "nm": (Fraction(1, 10 ** 9), LENGTH), "um": (Fraction(1, 10 ** 6), LENGTH), "mm": (Fraction(1, 1000), LENGTH),
    "cm": (Fraction(1, 100), LENGTH), "m": (Fraction(1), LENGTH), "km": (Fraction(1000), LENGTH),
    "mm2": (Fraction(1, 10 ** 6), AREA), "cm2": (Fraction(1, 10 ** 4), AREA), "m2": (Fraction(1), AREA),
    "uL": (Fraction(1, 10 ** 9), VOLUME), "mL": (Fraction(1, 10 ** 6), VOLUME), "L": (Fraction(1, 1000), VOLUME),
    "m3": (Fraction(1), VOLUME),
    # Time & frequency
    "ns": (Fraction(1, 10 ** 9), TIME), "us": (Fraction(1, 10 ** 6), TIME), "ms": (Fraction(1, 1000), TIME),
    "s": (Fraction(1), TIME), "min": (Fraction(60), TIME), "h": (Fraction(3600), TIME),
    "Hz": (Fraction(1), FREQUENCY), "kHz": (Fraction(1000), FREQUENCY),
    "MHz": (Fraction(10 ** 6), FREQUENCY), "GHz": (Fraction(10 ** 9), FREQUENCY),
    # Kinematics & mechanics
    "m_per_s": (Fraction(1), VELOCITY), "km_per_s": (Fraction(1000), VELOCITY),
    "m_per_s2": (Fraction(1), ACCELERATION), "kg_m_per_s": (Fraction(1), MOMENTUM),
    "N": (Fraction(1), FORCE), "kg_per_m3": (Fraction(1), DENSITY),
    "Pa": (Fraction(1), PRESSURE), "kPa": (Fraction(1000), PRESSURE), "MPa": (Fraction(10 ** 6), PRESSURE),
    "bar": (Fraction(10 ** 5), PRESSURE), "atm": (Fraction(101325), PRESSURE),
    # Energy, power, thermodynamics, action
    "zJ": (Fraction(1, 10 ** 21), ENERGY), "pJ": (Fraction(1, 10 ** 12), ENERGY),
    "nJ": (Fraction(1, 10 ** 9), ENERGY), "uJ": (Fraction(1, 10 ** 6), ENERGY),
    "mJ": (Fraction(1, 1000), ENERGY), "J": (Fraction(1), ENERGY),
    "kJ": (Fraction(1000), ENERGY), "MJ": (Fraction(10 ** 6), ENERGY), "Wh": (Fraction(3600), ENERGY),
    "eV": (Fraction(1602176634, 10 ** 28), ENERGY), "keV": (Fraction(1602176634, 10 ** 25), ENERGY),
    "MeV": (Fraction(1602176634, 10 ** 22), ENERGY), "GeV": (Fraction(1602176634, 10 ** 19), ENERGY),
    "mW": (Fraction(1, 1000), POWER), "W": (Fraction(1), POWER),
    "kW": (Fraction(1000), POWER), "MW": (Fraction(10 ** 6), POWER),
    "J_s": (Fraction(1), ACTION), "J_per_K": (Fraction(1), ENTROPY),
    # Electromagnetism & membrane biophysics
    "pA": (Fraction(1, 10 ** 12), CURRENT), "nA": (Fraction(1, 10 ** 9), CURRENT),
    "uA": (Fraction(1, 10 ** 6), CURRENT), "mA": (Fraction(1, 1000), CURRENT), "A": (Fraction(1), CURRENT),
    "nV": (Fraction(1, 10 ** 9), VOLTAGE), "uV": (Fraction(1, 10 ** 6), VOLTAGE),
    "mV": (Fraction(1, 1000), VOLTAGE), "V": (Fraction(1), VOLTAGE), "kV": (Fraction(1000), VOLTAGE),
    "C": (Fraction(1), CHARGE), "Ah": (Fraction(3600), CHARGE), "mAh": (Fraction(18, 5), CHARGE),
    "ohm": (Fraction(1), RESISTANCE), "kohm": (Fraction(1000), RESISTANCE), "Mohm": (Fraction(10 ** 6), RESISTANCE),
    "pS": (Fraction(1, 10 ** 12), CONDUCTANCE), "nS": (Fraction(1, 10 ** 9), CONDUCTANCE),
    "uS": (Fraction(1, 10 ** 6), CONDUCTANCE), "mS": (Fraction(1, 1000), CONDUCTANCE), "S": (Fraction(1), CONDUCTANCE),
    "pF": (Fraction(1, 10 ** 12), CAPACITANCE), "nF": (Fraction(1, 10 ** 9), CAPACITANCE),
    "uF": (Fraction(1, 10 ** 6), CAPACITANCE), "mF": (Fraction(1, 1000), CAPACITANCE), "F": (Fraction(1), CAPACITANCE),
    "uH": (Fraction(1, 10 ** 6), INDUCTANCE), "mH": (Fraction(1, 1000), INDUCTANCE), "H": (Fraction(1), INDUCTANCE),
    "Wb": (Fraction(1), MAGNETIC_FLUX),
    "uT": (Fraction(1, 10 ** 6), MAGNETIC_FIELD), "mT": (Fraction(1, 1000), MAGNETIC_FIELD), "T": (Fraction(1), MAGNETIC_FIELD),
    # Temperature & chemistry / biology
    "K": (Fraction(1), TEMPERATURE),
    "nmol": (Fraction(1, 10 ** 9), AMOUNT), "umol": (Fraction(1, 10 ** 6), AMOUNT),
    "mmol": (Fraction(1, 1000), AMOUNT), "mol": (Fraction(1), AMOUNT),
    "nM": (Fraction(1, 10 ** 6), CONCENTRATION), "uM": (Fraction(1, 1000), CONCENTRATION),
    "mM": (Fraction(1), CONCENTRATION), "molar": (Fraction(1000), CONCENTRATION),
    # Information & CS
    "bit": (Fraction(1), INFORMATION), "bits": (Fraction(1), INFORMATION),
    "byte": (Fraction(8), INFORMATION), "bytes": (Fraction(8), INFORMATION),
    "KB": (Fraction(8000), INFORMATION), "MB": (Fraction(8 * 10 ** 6), INFORMATION),
    "GB": (Fraction(8 * 10 ** 9), INFORMATION), "TB": (Fraction(8 * 10 ** 12), INFORMATION),
    "KiB": (Fraction(8 * 1024), INFORMATION), "MiB": (Fraction(8 * 1024 ** 2), INFORMATION),
    "GiB": (Fraction(8 * 1024 ** 3), INFORMATION),
    "bps": (Fraction(1), INFORMATION_RATE), "kbps": (Fraction(1000), INFORMATION_RATE),
    "Mbps": (Fraction(10 ** 6), INFORMATION_RATE), "Gbps": (Fraction(10 ** 9), INFORMATION_RATE),
    # Dimensionless
    "percent": (Fraction(1, 100), NONE), "ppm": (Fraction(1, 10 ** 6), NONE),
    "ppb": (Fraction(1, 10 ** 9), NONE), "rad": (Fraction(1), NONE),
}
CELSIUS = "°C"
UNIT_WORDS = set(UNITS) | {CELSIUS}


class FLError(Exception):
    def __init__(self, code, reason, position=None, word=None, candidates=(), suggestion=None):
        super().__init__(f"{code}: {reason}")
        self.code, self.reason, self.position, self.word = code, reason, position, word
        self.candidates, self.suggestion = list(candidates), suggestion

    def as_dict(self):
        return {"code": self.code, "position": self.position, "word": self.word, "reason": self.reason,
                "candidates": self.candidates, "suggestion": self.suggestion}


def tokenize(text):
    tokens, position = [], 0
    stripped = text.rstrip()
    while position < len(stripped):
        match = TOKEN_RE.match(stripped, position)
        if not match:
            raise FLError("FEL_NO_PARSE", f"cannot read the text at {stripped[position:position + 12]!r}", position)
        tokens.append((match.group(1), match.start(1)))
        position = match.end()
    return tokens


def add_dims(a, b, sign=1):
    return tuple(x + sign * y for x, y in zip(a, b))


class Slot:
    def __init__(self, name, type_):
        self.name, self.type = name, type_


class Head:
    def __init__(self, record, items, result=None, body=None):
        self.record, self.items, self.result, self.body = record, items, result, body
        self.id, self.term = record["id"], record["term"]
        self.literals = {item for item in items if isinstance(item, str)}
        # "A dog D is hungry." also reads "D is not hungry." as its negation.
        self.negated = None
        if "is" in items:
            at = items.index("is")
            self.negated = items[:at + 1] + ["not"] + items[at + 1:]


class Environment:
    """The definitions in force at one moment."""

    def __init__(self, definitions):
        self.types, self.type_ids, self.names = {}, {}, {}
        self.atoms, self.functions, self.heads_by_id = [], [], {}
        self.axioms, self.errors, self.uses = {}, {}, {}
        self.lexicon = set(KEYWORDS) | UNIT_WORDS
        words = [r for r in definitions if r["subkind"] == "word"]
        pending = [(r, r["text"].strip()) for r in words]
        declared = self.declare_types(pending)
        pending = [item for item in pending if item[0]["id"] not in declared]
        pending = self.declare_heads(pending)
        for record, text in pending:
            self.errors[record["id"]] = FLError("FEL_DEFINITION", f"not a definition form: {text!r}")
        self.check_bodies()
        for record in definitions:
            if record["subkind"] != "word":
                self.check_axiom(record)

    def declare_types(self, pending):
        declared, parents = set(), {}
        for record, text in pending:
            match = re.fullmatch(r"(?:A|An) (.+?) is a kind of (.+?)\.", text)
            if match:
                declared.add(record["id"])
                parents[match.group(1)] = (match.group(2), record)
        for name, (parent, record) in parents.items():
            if parent != "object" and parent not in parents and parent not in DIMENSIONS:
                self.errors[record["id"]] = FLError("FEL_DEFINITION", f"type {parent!r} is not defined", word=parent)
            elif self.reaches(name, parents):
                self.errors[record["id"]] = FLError("FEL_DEFINITION", f"type {name!r} is part of a cycle", word=name)
            else:
                self.types[name], self.type_ids[name] = parent, record["id"]
                self.uses[record["id"]] = {parents[parent][1]["id"]} if parent in parents else set()
                self.lexicon.update(name.split())
        return declared

    @staticmethod
    def reaches(name, parents):
        seen, current = set(), name
        while current in parents:
            if current in seen:
                return True
            seen.add(current)
            current = parents[current][0]
        return False

    def is_type(self, name):
        return name == "object" or name in self.types or name in DIMENSIONS

    def subtype(self, child, parent):
        if parent == "object":
            return True
        while child is not None:
            if child == parent:
                return True
            child = self.types.get(child)
        return False

    def declare_heads(self, pending):
        unknown = []
        for record, text in pending:
            named = re.fullmatch(r"(?:A|An) (.+?) named ([A-Za-z_][A-Za-z0-9_]*)\.", text)
            if named:
                self.declare_name(record, named.group(1), named.group(2))
                continue
            try:
                self.declare_head(record, text)
            except FLError as error:
                self.errors[record["id"]] = error
            except ValueError:
                unknown.append((record, text))
        return unknown

    def declare_name(self, record, type_, name):
        if not self.is_type(type_):
            self.errors[record["id"]] = FLError("FEL_DEFINITION", f"type {type_!r} is not defined", word=type_)
        elif name.lower() in PRONOUNS or name.lower() in KEYWORDS or name in UNIT_WORDS:
            self.errors[record["id"]] = FLError("FEL_DEFINITION", f"{name!r} is a reserved word, so it cannot name a thing", word=name)
        elif name in self.names:
            self.errors[record["id"]] = FLError("FEL_DEFINITION", f"{name} is defined twice", word=name)
        else:
            self.names[name] = (type_, record["id"])
            self.uses[record["id"]] = self.type_uses(type_)
            self.lexicon.add(name)

    def type_uses(self, type_):
        return {self.type_ids[type_]} if type_ in self.type_ids else set()

    def declare_head(self, record, text):
        if not text.endswith("."):
            raise ValueError
        text = text[:-1]
        body, result = None, None
        function = re.fullmatch(r"The (.+?) is (?:a|an) ([^ ]+(?: [^ ]+)*)", text)
        if " means " in text:
            text, body = text.split(" means ", 1)
            if text.startswith("The "):
                raise FLError("FEL_DEFINITION", "a quantity or part is declared with \"is a\", not \"means\"")
        elif function:
            text, result = "The " + function.group(1), function.group(2)
            if not self.is_type(result):
                raise FLError("FEL_DEFINITION", f"type {result!r} is not defined", word=result)
        items, used = self.head_items(record, text)
        if set(used) != {slot["name"] for slot in record["slots"]}:
            missing = sorted({slot["name"] for slot in record["slots"]} - set(used))
            raise FLError("FEL_DEFINITION", f"slot {', '.join(missing) or '?'} appears in slots but not in the head")
        is_function = text.startswith("The ")
        if is_function:
            items = items[1:]
        if not any(isinstance(item, str) for item in items):
            raise ValueError
        head = Head(record, items, result, body)
        (self.functions if is_function else self.atoms).append(head)
        self.heads_by_id[head.id] = head
        self.lexicon.update(head.literals)
        if head.term.count("_"):
            self.lexicon.add(head.term)
        self.uses[head.id] = set().union(*[self.type_uses(slot["type"]) for slot in record["slots"]], self.type_uses(result or ""))

    def head_items(self, record, text):
        words = [token for token, _ in tokenize(text)]
        items, used, i = [], [], 0
        slots = {slot["name"]: slot["type"] for slot in record["slots"]}
        for type_ in slots.values():
            if not self.is_type(type_):
                raise FLError("FEL_DEFINITION", f"type {type_!r} is not defined", word=type_)
        while i < len(words):
            matched = False
            if words[i].lower() in ("a", "an"):
                for name, type_ in slots.items():
                    span = type_.split()
                    end = i + 1 + len(span)
                    if words[i + 1:end] == span and end < len(words) and words[end] == name:
                        if name in used:
                            raise FLError("FEL_DEFINITION", f"slot {name} appears twice", word=name)
                        items.append(Slot(name, type_))
                        used.append(name)
                        i, matched = end + 1, True
                        break
            if not matched:
                if words[i] in slots:
                    raise FLError("FEL_DEFINITION", f"slot {words[i]} must be introduced with its type", word=words[i])
                items.append(words[i].lower() if i == 0 and words[i] not in self.types else words[i])
                i += 1
        return items, used

    def check_bodies(self):
        for head in self.atoms:
            if head.body is None:
                continue
            scope = {slot["name"]: slot["type"] for slot in head.record["slots"]}
            try:
                parsed = self.parse(head.body + ".", scope)
            except FLError as error:
                self.errors[head.id] = FLError("FEL_DEFINITION", f"body: {error.reason}", word=error.word)
                continue
            head.ast = parsed.ast
            self.uses[head.id] |= parsed.uses
        depends = {h.id: {u for u in self.uses.get(h.id, ()) if u in self.heads_by_id} for h in self.atoms}
        for head in self.atoms:
            if head.id in self.closure(head.id, depends):
                self.errors[head.id] = FLError("FEL_DEFINITION", f"{head.term} is defined in terms of itself", word=head.term)
                head.body, head.ast = None, None

    @staticmethod
    def closure(start, depends):
        seen, stack = set(), list(depends.get(start, ()))
        while stack:
            current = stack.pop()
            if current not in seen:
                seen.add(current)
                stack.extend(depends.get(current, ()))
        return seen

    def check_axiom(self, record):
        try:
            parsed = self.parse(record["text"])
        except FLError as error:
            self.errors[record["id"]] = error
        else:
            self.axioms[record["id"]] = parsed.ast
            self.uses[record["id"]] = parsed.uses

    def parse(self, text, scope=None):
        return Sentence(self, text).parse(dict(scope or {}))

    def type_of(self, term, scope):
        """Return a type name, a dimension vector, or None."""
        tag = term[0]
        if tag == "var":
            return scope.get(term[1])
        if tag == "intro":
            return term[1]
        if tag == "name":
            return self.names[term[1]][0]
        if tag == "fn":
            return self.heads_by_id[term[1]].result
        if tag == "ref":
            return "object"
        return self.dim_of(term, scope)

    def dim_of(self, term, scope):
        tag = term[0]
        if tag == "qty":
            return term[2]
        if tag == "range":
            return term[1][2]
        if tag in ("add", "sub"):
            a, b = self.dim_of(term[1], scope), self.dim_of(term[2], scope)
            return a if a is not None and a == b else None
        if tag in ("mul", "div"):
            a, b = self.dim_of(term[1], scope), self.dim_of(term[2], scope)
            return None if a is None or b is None else add_dims(a, b, 1 if tag == "mul" else -1)
        kind = self.type_of(term, scope)
        return DIMENSIONS.get(self.quantity_root(kind)) if isinstance(kind, str) else None

    def quantity_root(self, kind):
        while kind is not None and kind not in DIMENSIONS:
            kind = self.types.get(kind)
        return kind

    def fits(self, term, slot_type, scope):
        root = self.quantity_root(slot_type)
        if root is not None:
            return self.dim_of(term, scope) == DIMENSIONS[root]
        kind = self.type_of(term, scope)
        return slot_type == "object" or (isinstance(kind, str) and self.subtype(kind, slot_type))


class Parsed:
    def __init__(self, ast, uses):
        self.ast, self.uses = ast, uses


class Sentence:
    def __init__(self, env, text):
        self.env, self.text = env, text
        self.tokens = tokenize(text)
        self.words = [token for token, _ in self.tokens]
        self.mixed = False
        self.check_types = self.check_dims = True
        self.allow_missing = False
        self.mismatch = None
        present = set(self.words)
        lowered = {word.lower() for word in present}
        self.atoms = [h for h in env.atoms if self.relevant(h, present, lowered)]
        self.functions = [h for h in env.functions if self.relevant(h, present, lowered)]

    @staticmethod
    def relevant(head, present, lowered):
        return all(word in present or word.lower() in lowered or head.term.endswith("_" + word) for word in head.literals)

    def parse(self, scope):
        if not self.words:
            raise FLError("FEL_NO_PARSE", "the statement is empty")
        if self.words[-1] != ".":
            raise FLError("FEL_NO_PARSE", "a statement ends with a period", len(self.text))
        self.scope = scope
        parses = self.complete(scope)
        if parses:
            return self.finish(parses, scope)
        self.diagnose_words(scope)
        if self.mixed:
            raise FLError("FEL_MIXED_LOGIC", "add parentheses to show which comes first", word="or",
                          suggestion="Wrap one side of the \"or\" in parentheses.")
        self.check_dims = False
        if self.complete(scope):
            raise FLError("FEL_DIMENSION", "this compares or combines quantities of different dimensions")
        self.check_types = False
        self.mismatch = None
        if self.complete(scope):
            raise self.mismatch or FLError("FEL_SLOT_TYPE", "a slot has the wrong type")
        self.allow_missing = True
        self.mismatch = None
        if self.complete(scope):
            raise self.mismatch or FLError("FEL_SLOT_MISSING", "a slot is unfilled")
        raise FLError("FEL_NO_PARSE", "no word pattern fits this sentence", candidates=self.nearest_patterns())

    def nearest_patterns(self):
        present = set(self.words)
        scored = sorted(self.env.atoms, key=lambda h: -len(h.literals & present))
        return [h.record["text"] for h in scored[:3] if h.literals & present]

    def complete(self, scope):
        end = len(self.words) - 1
        results = {}
        for ast, position, _ in self.clause(0, scope):
            if position == end:
                results.setdefault(ast, None)
        return list(results)

    def finish(self, parses, scope):
        if len(parses) > 1:
            senses = sorted({self.env.heads_by_id[i].term for ast in parses for i in head_ids(ast)
                             if sum(1 for other in parses if i in head_ids(other)) < len(parses)})
            raise FLError("FEL_AMBIGUOUS", f"this sentence has {len(parses)} parses; name the sense you mean",
                          candidates=senses)
        ast = normalize(parses[0])
        return Parsed(ast, self.collect_uses(ast))

    def collect_uses(self, ast):
        found = set(head_ids(ast))
        for name in names_in(ast):
            found.add(self.env.names[name][1])
        for type_ in types_in(ast):
            found |= self.env.type_uses(type_)
        return found

    def diagnose_words(self, scope):
        introduced, i = set(), 0
        for i, word in enumerate(self.words):
            if word.lower() in ("a", "an", "every", "some"):
                for type_ in self.type_spans(i + 1):
                    end = i + 1 + len(type_.split())
                    if end < len(self.words):
                        introduced.add(end)
        for i, word in enumerate(self.words):
            if word in scope or i in introduced or word in ",().":
                continue
            lowered = word.lower()
            known = word in self.env.lexicon or lowered in self.env.lexicon
            if NUMBER_RE.match(word) or REFERENCE_RE.match(word) or known:
                continue
            if lowered == "it":
                raise FLError("FEL_PRONOUN", "\"it\" must point to exactly one thing introduced earlier in the sentence; name the things instead",
                              self.tokens[i][1], word, suggestion="If a dog D chases a cat C, then C runs.")
            if lowered in PRONOUNS:
                raise FLError("FEL_PRONOUN", f"\"{word}\" is not allowed; use the name of the thing you mean",
                              self.tokens[i][1], word)
            if VARIABLE_RE.match(word):
                raise FLError("FEL_SCOPE", f"{word} is not introduced in this sentence", self.tokens[i][1], word)
            pool = [h.term for h in self.env.atoms + self.env.functions] + list(self.env.names)
            prefixed = [term for term in pool if term.startswith(lowered + "_")]
            near = prefixed or difflib.get_close_matches(word, pool, n=3)
            raise FLError("FEL_UNDEFINED", f"\"{word}\" has no definition", self.tokens[i][1], word, near[:3])

    def type_spans(self, i):
        spans = []
        for name in list(self.env.types) + list(DIMENSIONS) + ["object"]:
            span = name.split()
            if self.words[i:i + len(span)] == span:
                spans.append(name)
        return spans

    def at(self, i, word):
        if i >= len(self.words):
            return False
        return self.words[i] == word or (i == 0 and self.words[i].lower() == word)

    def clause(self, i, scope):
        if self.at(i, "if"):
            for ante, j, inner in self.clause(i + 1, scope):
                # "If P, then Q." and "If P then Q." read the same.
                start = j + 2 if self.at(j, ",") and self.at(j + 1, "then") else j + 1 if self.at(j, "then") else None
                if start is not None:
                    for cons, k, final in self.clause(start, inner):
                        yield ("if", ante, cons), k, final
            return
        for word in ("every", "some", "no"):
            if self.at(i, word):
                for type_ in self.type_spans(i + 1):
                    j = i + 1 + len(type_.split())
                    if j + 1 < len(self.words) and NAME_RE.match(self.words[j]) and self.at(j + 1, ","):
                        # "Every dog X, X chases a cat."
                        name = self.words[j]
                        for body, k, final in self.clause(j + 2, {**scope, name: type_}):
                            yield self.quantified(word, type_, name, body), k, {key: v for key, v in final.items() if key != name or key in scope}
                    elif j < len(self.words):
                        # "Every dog chases a cat.": the noun phrase is the subject of what follows.
                        name = self.fresh(i)
                        inner = {**scope, name: type_}
                        for body, k, final in self.predicate(j, ("var", name), inner):
                            yield self.quantified(word, type_, name, body), k, {key: v for key, v in final.items() if key != name or key in scope}
                return
        yield from self.chain(i, scope)

    @staticmethod
    def quantified(word, type_, name, body):
        if word == "no":
            return ("every", type_, name, ("not", body))
        return (word, type_, name, body)

    def fresh(self, i):
        """The name of the unnamed thing a noun phrase at token i introduces; names never collide with words."""
        return f"_{i}"

    def predicate(self, i, subject, scope):
        """What follows a quantified subject: "chases a cat", "is a canid", "is not hungry"."""
        for head in self.atoms:
            if not head.items or not isinstance(head.items[0], Slot):
                continue
            if not self.env.fits(subject, head.items[0].type, scope):
                if self.check_types:
                    continue
            for items, negate in ((head.items, False), (head.negated, True)):
                if items is None:
                    continue
                for args, j, inner in self.match(head, 1, i, scope, i, items):
                    ast = ("atom", head.id, subject, *args)
                    yield (("not", ast) if negate else ast), j, inner
        yield from self.comparison(subject, i, scope)

    def chain(self, i, scope):
        for first, j, inner in self.unary(i, scope):
            yield from self.extend([first], None, j, inner)

    def extend(self, parts, op, i, scope):
        if op is None:
            yield parts[0], i, scope
        else:
            yield (op, *parts), i, scope
        for word in ("and", "or"):
            if self.at(i, word):
                if op is not None and op != word:
                    self.mixed = True
                    return
                for part, j, inner in self.unary(i + 1, scope):
                    yield from self.extend(parts + [part], word, j, inner)

    def unary(self, i, scope):
        if self.at(i, "not"):
            for inner_ast, j, inner in self.unary(i + 1, scope):
                yield ("not", inner_ast), j, inner
            return
        if self.at(i, "("):
            for ast, j, inner in self.clause(i + 1, scope):
                if self.at(j, ")"):
                    yield ast, j + 1, inner
            return
        yield from self.atom(i, scope)

    def atom(self, i, scope):
        for head in self.atoms:
            for items, negate in ((head.items, False), (head.negated, True)):
                if items is None:
                    continue
                for args, j, inner in self.match(head, 0, i, scope, i, items):
                    ast = ("atom", head.id, *args)
                    yield (("not", ast) if negate else ast), j, inner
        for left, j, inner in self.term(i, scope):
            yield from self.comparison(left, j, inner)

    def comparison(self, left, j, scope):
        if not self.at(j, "is"):
            return
        if self.at(j + 1, "not"):
            # "X is not a dog.", "X is not 5 metre."
            for ast, k, inner in self.relation(left, j + 1, scope):
                yield ("not", ast), k, inner
            return
        yield from self.relation(left, j, scope)

    def relation(self, left, j, scope):
        """What follows "is" (j at "is") or "is not" (j at "not")."""
        for phrase, tag in ((("at", "least"), "ge"), (("at", "most"), "le"),
                            (("greater", "than"), "gt"), (("less", "than"), "lt")):
            if self.at(j + 1, phrase[0]) and self.at(j + 2, phrase[1]):
                for right, k, inner in self.term(j + 3, scope):
                    if self.same_dimension(left, right, inner):
                        yield ("cmp", tag, left, right), k, inner
                return
        if self.at(j + 1, "between"):
            for low, k, inner in self.term(j + 2, scope):
                if self.at(k, "and"):
                    for high, m, final in self.term(k + 1, inner):
                        if self.same_dimension(left, low, final) and self.same_dimension(left, high, final):
                            yield ("between", left, low, high), m, final
            return
        for right, k, inner in self.term(j + 1, scope):
            if right[0] == "intro" and right[2].startswith("_"):
                # "X is a dog.": kind membership, not identity with some unnamed dog.
                yield ("isa", left, right[1]), k, scope
                continue
            if right[0] == "range":
                if self.same_dimension(left, right, inner):
                    yield ("between", left, right[1], right[2]), k, inner
            elif self.identity_ok(left, right, inner):
                yield ("is", left, right), k, inner

    def same_dimension(self, a, b, scope):
        if not self.check_dims:
            return True
        one, two = self.env.dim_of(a, scope), self.env.dim_of(b, scope)
        return one is not None and one == two

    def identity_ok(self, a, b, scope):
        one, two = self.env.dim_of(a, scope), self.env.dim_of(b, scope)
        if one is None and two is None:
            return True
        return self.same_dimension(a, b, scope)

    def term(self, i, scope):
        if i >= len(self.words):
            return
        word = self.words[i]
        if NUMBER_RE.match(word):
            yield from self.quantity(i, scope)
        elif REFERENCE_RE.match(word):
            yield ("ref", word), i + 1, scope
        elif self.at(i, "a") or self.at(i, "an"):
            yield from self.article(i, scope)
        elif self.at(i, "the"):
            yield from self.definite(i, scope)
        elif word in scope:
            yield ("var", word), i + 1, scope
        elif word in self.env.names:
            yield ("name", word), i + 1, scope
        elif word.lower() == "it":
            # "it" is allowed only when exactly one thing has been introduced in this sentence.
            local = [name for name in scope if name not in self.scope]
            if len(local) == 1:
                yield ("var", local[0]), i + 1, scope

    def read_quantity(self, i):
        """Return (si_value, dimension, offset, next_index) or None."""
        if i >= len(self.words) or not NUMBER_RE.match(self.words[i]):
            return None
        value = Fraction(Decimal(self.words[i]))
        factor, dim, j, offset = Fraction(1), NONE, i + 1, Fraction(0)
        while j < len(self.words) and self.words[j] in UNIT_WORDS:
            if self.words[j] == CELSIUS:
                offset = Fraction(27315, 100)
                dim = add_dims(dim, TEMPERATURE)
            else:
                unit_factor, unit_dim = UNITS[self.words[j]]
                factor *= unit_factor
                dim = add_dims(dim, unit_dim)
            j += 1
        return value * factor + offset, dim, bool(offset), j

    def quantity(self, i, scope):
        read = self.read_quantity(i)
        value, dim, offset, j = read
        base = ("qty", value, dim, offset)
        if self.at(j, "plus") and self.at(j + 1, "or") and self.at(j + 2, "minus"):
            spread = self.read_quantity(j + 3)
            if spread is None:
                return
            amount, spread_dim, _, k = spread
            if spread_dim == NONE and j + 3 < k and self.words[k - 1] == "percent":
                amount = abs(value - (Fraction(27315, 100) if offset else 0)) * amount
            elif spread_dim != dim:
                return
            yield ("range", ("qty", value - amount, dim, offset), ("qty", value + amount, dim, offset)), k, scope
        else:
            yield base, j, scope

    def article(self, i, scope):
        for type_ in self.type_spans(i + 1):
            j = i + 1 + len(type_.split())
            if j >= len(self.words):
                continue
            if self.at(j, "named") and j + 1 < len(self.words) and self.words[j + 1] in self.env.names:
                name = self.words[j + 1]
                if self.env.subtype(self.env.names[name][0], type_):
                    yield ("name", name), j + 2, scope
            elif VARIABLE_RE.match(self.words[j]) and self.words[j] not in scope and self.words[j] not in self.env.names:
                # "a dog D": D names it for the rest of the sentence.
                name = self.words[j]
                yield ("intro", type_, name), j + 1, {**scope, name: type_}
            else:
                # "a dog": an unnamed one.
                name = self.fresh(i)
                yield ("intro", type_, name), j, {**scope, name: type_}

    def definite(self, i, scope):
        if i + 2 < len(self.words) and self.words[i + 1] in ARITHMETIC and self.at(i + 2, "of"):
            tag = ARITHMETIC[self.words[i + 1]]
            for left, j, inner in self.term(i + 3, scope):
                if self.at(j, "and"):
                    for right, k, final in self.term(j + 1, inner):
                        if tag in ("add", "sub") and not self.same_dimension(left, right, final):
                            continue
                        yield (tag, left, right), k, final
            return
        for head in self.functions:
            for args, j, inner in self.match(head, 0, i + 1, scope, i + 1):
                yield ("fn", head.id, *args), j, inner
        # "the dog": the one dog introduced earlier in this sentence, if there is exactly one.
        for type_ in self.type_spans(i + 1):
            j = i + 1 + len(type_.split())
            local = [name for name, kind in scope.items() if name not in self.scope
                     and isinstance(kind, str) and self.env.subtype(kind, type_)]
            if len(local) == 1:
                yield ("var", local[0]), j, scope

    def match(self, head, index, i, scope, start, items=None):
        items = head.items if items is None else items
        if index == len(items):
            yield (), i, scope
            return
        item = items[index]
        if isinstance(item, str):
            if self.literal(head, item, index, i, start):
                yield from self.match(head, index + 1, i + 1, scope, start, items)
            return
        found = False
        for filler, j, inner in self.term(i, scope):
            found = True
            if not self.env.fits(filler, item.type, inner):
                if self.check_types:
                    continue
                self.note_mismatch(head, item, i, j)
            for rest, k, final in self.match(head, index + 1, j, inner, start, items):
                yield (filler, *rest), k, final
        if self.allow_missing and not found:
            self.mismatch = self.mismatch or FLError(
                "FEL_SLOT_MISSING", f"\"{head.term}\" needs {article_for(item.type)} {item.type} here",
                self.position(i), head.term)
            for rest, k, final in self.match(head, index + 1, i, scope, start, items):
                yield (("missing", item.name), *rest), k, final

    def position(self, i):
        return self.tokens[i][1] if i < len(self.tokens) else len(self.text)

    def literal(self, head, item, index, i, start):
        if i >= len(self.words):
            return False
        word = self.words[i]
        if word == item or (i == 0 and index == 0 and word.lower() == item.lower()):
            return True
        return word == head.term and head.term.endswith("_" + item)

    def note_mismatch(self, head, item, i, j):
        if self.mismatch is None:
            text = " ".join(self.words[i:j])
            self.mismatch = FLError("FEL_SLOT_TYPE", f"\"{head.term}\" needs {article_for(item.type)} {item.type}, and {text} is not one",
                                    self.position(i), text)


def article_for(word):
    return "an" if word[:1].lower() in "aeio" else "a"


def walk(node):
    yield node
    for child in node:
        if isinstance(child, tuple):
            yield from walk(child)


def head_ids(ast):
    return [node[1] for node in walk(ast) if node and node[0] in ("atom", "fn")]


def names_in(ast):
    return [node[1] for node in walk(ast) if len(node) == 2 and node[0] == "name"]


def types_in(ast):
    found = []
    for node in walk(ast):
        if node and node[0] in ("every", "some") and len(node) == 4:
            found.append(node[1])
        elif node and node[0] == "isa":
            found.append(node[2])
    return found


def intros(node):
    tag = node[0]
    if tag == "intro":
        return [node]
    if tag in ("if", "every", "some"):
        return []
    found = []
    for child in node:
        if isinstance(child, tuple):
            for intro in intros(child):
                if intro not in found:
                    found.append(intro)
    return found


def wrap(quantifier, found, body):
    for intro in reversed(found):
        body = (quantifier, intro[1], intro[2], body)
    return body


def strip(node):
    tag = node[0]
    if tag == "intro":
        return ("var", node[2])
    if tag == "if":
        return wrap("every", intros(node[1]), ("if", strip(node[1]), normalize(node[2])))
    if tag in ("every", "some") and len(node) == 4:
        return (tag, node[1], node[2], normalize(node[3]))
    return tuple(strip(child) if isinstance(child, tuple) else child for child in node)


def normalize(node):
    return wrap("some", intros(node), strip(node))


def substitute(node, name, term):
    if len(node) == 2 and node[0] == "var":
        return term if node[1] == name else node
    if node[0] in ("every", "some") and len(node) == 4 and node[2] == name:
        return node
    return tuple(substitute(child, name, term) if isinstance(child, tuple) else child for child in node)


def canon(node, bound=()):
    if len(node) == 2 and node[0] == "var" and node[1] in bound:
        return ("bound", len(bound) - 1 - bound[::-1].index(node[1]))
    if node[0] in ("every", "some") and len(node) == 4:
        return (node[0], node[1], canon(node[3], bound + (node[2],)))
    return tuple(canon(child, bound) if isinstance(child, tuple) else child for child in node)


def same(a, b):
    return canon(a) == canon(b)


def free_variables(node, bound=()):
    if len(node) == 2 and node[0] == "var":
        return set() if node[1] in bound else {node[1]}
    if node[0] in ("every", "some") and len(node) == 4:
        return free_variables(node[3], bound + (node[2],))
    found = set()
    for child in node:
        if isinstance(child, tuple):
            found |= free_variables(child, bound)
    return found


def binders(node):
    return {n[2] for n in walk(node) if n and n[0] in ("every", "some") and len(n) == 4}


def unify(pattern, target, name, binding):
    if len(pattern) == 2 and pattern[0] == "var" and pattern[1] == name:
        if name in binding:
            return same(binding[name], target)
        binding[name] = target
        return True
    if len(pattern) != len(target):
        return False
    for a, b in zip(pattern, target):
        if isinstance(a, tuple) and isinstance(b, tuple):
            if not unify(a, b, name, binding):
                return False
        elif a != b:
            return False
    return True


def replacements(node, old, new):
    """Every result of replacing exactly one occurrence of old with new."""
    if same(node, old):
        yield new
    for index, child in enumerate(node):
        if isinstance(child, tuple):
            for changed in replacements(child, old, new):
                yield node[:index] + (changed,) + node[index + 1:]


def replace_all(node, old, new):
    if same(node, old):
        return new
    return tuple(replace_all(child, old, new) if isinstance(child, tuple) else child for child in node)


def unfoldings(env, node, head):
    if node[0] == "atom" and node[1] == head.id:
        arguments = ordered_arguments(head, node)
        captured = set().union(*[free_variables(argument) for argument in arguments]) & binders(head.ast)
        if not captured:
            body = head.ast
            for slot in head.record["slots"]:
                body = substitute(body, slot["name"], ("var", "\0" + slot["name"]))
            for slot, argument in zip(head.record["slots"], arguments):
                body = substitute(body, "\0" + slot["name"], argument)
            yield body
    for index, child in enumerate(node):
        if isinstance(child, tuple):
            for changed in unfoldings(env, child, head):
                yield node[:index] + (changed,) + node[index + 1:]


def ordered_arguments(head, node):
    by_name = {item.name: argument for item, argument in zip([i for i in head.items if isinstance(i, Slot)], node[2:])}
    return [by_name[slot["name"]] for slot in head.record["slots"]]


class Bounds:
    def __init__(self, low=None, high=None, offset=False, low_strict=False, high_strict=False):
        self.low, self.high, self.offset = low, high, offset
        self.low_strict, self.high_strict = low_strict, high_strict

    def key(self):
        return (self.low, self.high, self.offset, self.low_strict, self.high_strict)

    def empty(self):
        return (self.low is not None and self.high is not None and
                (self.low > self.high or (self.low == self.high and (self.low_strict or self.high_strict))))


class Facts(dict):
    """Bounds known for terms, plus the math links ({head id: "Real.sqrt", ...}) that can be computed."""

    def __init__(self, links=None):
        super().__init__()
        self.links = links or {}


def math_links(env):
    return {identifier: head.record["lean"] for identifier, head in env.heads_by_id.items()
            if head.record.get("lean") in felmath.FUNCTIONS}


def evaluate(term, facts):
    tag = term[0]
    if tag == "fn" and term[1] in getattr(facts, "links", {}):
        args = [evaluate(argument, facts) for argument in term[2:]]
        if any(a.offset for a in args):
            raise FLError("FEL_PROOF_STEP", "a math function of an offset unit; use kelvin")
        found = felmath.bounds(facts.links[term[1]], [(a.low, a.high) for a in args])
        known = facts.get(canon(term))
        if found is None:
            return known or Bounds()
        low, high = found
        low_strict, high_strict = False, False
        if known is not None:
            if known.low is not None and (known.low > low or (known.low == low and known.low_strict)):
                low, low_strict = known.low, known.low_strict
            if known.high is not None and (known.high < high or (known.high == high and known.high_strict)):
                high, high_strict = known.high, known.high_strict
        return Bounds(low, high, False, low_strict, high_strict)
    if tag == "qty":
        return Bounds(term[1], term[1], term[3])
    if tag == "range":
        return Bounds(term[1][1], term[2][1], term[1][3])
    if tag in ("add", "sub", "mul", "div"):
        a, b = evaluate(term[1], facts), evaluate(term[2], facts)
        if a.offset or b.offset:
            raise FLError("FEL_PROOF_STEP", "arithmetic on an offset unit; use kelvin or a temperature difference")
        if None in (a.low, a.high, b.low, b.high):
            return Bounds()
        if tag == "add":
            return Bounds(a.low + b.low, a.high + b.high, False, a.low_strict or b.low_strict, a.high_strict or b.high_strict)
        if tag == "sub":
            return Bounds(a.low - b.high, a.high - b.low, False, a.low_strict or b.high_strict, a.high_strict or b.low_strict)
        if tag == "div":
            if b.low <= 0 <= b.high:
                raise FLError("FEL_PROOF_STEP", "division by a range that includes zero")
            b = Bounds(1 / b.high, 1 / b.low, False, b.high_strict, b.low_strict)
        corners = []
        for va, sa in ((a.low, a.low_strict), (a.high, a.high_strict)):
            for vb, sb in ((b.low, b.low_strict), (b.high, b.high_strict)):
                prod = va * vb
                strict = False if ((va == 0 and not sa) or (vb == 0 and not sb)) else (sa or sb)
                corners.append((prod, strict))
        low_val = min(v for v, _ in corners)
        high_val = max(v for v, _ in corners)
        low_strict = all(s for v, s in corners if v == low_val)
        high_strict = all(s for v, s in corners if v == high_val)
        return Bounds(low_val, high_val, False, low_strict, high_strict)
    return facts.get(canon(term), Bounds())


def tighten(facts, term, low, high, low_strict=False, high_strict=False):
    key = canon(term)
    current = facts.get(key, Bounds())
    before = current.key()
    if low is not None:
        if current.low is None or low > current.low:
            current.low, current.low_strict = low, low_strict
        elif low == current.low and low_strict:
            current.low_strict = True
    if high is not None:
        if current.high is None or high < current.high:
            current.high, current.high_strict = high, high_strict
        elif high == current.high and high_strict:
            current.high_strict = True
    facts[key] = current
    return current.key() != before


def collect_facts(statements, links=None):
    facts = Facts(links)
    for _ in range(max(1, len(statements) + 1)):
        changed = False
        for statement in statements:
            tag = statement[0]
            if tag == "is":
                left, right = evaluate(statement[1], facts), evaluate(statement[2], facts)
                if right.low is not None or right.high is not None:
                    changed |= tighten(facts, statement[1], right.low, right.high, right.low_strict, right.high_strict)
                if left.low is not None or left.high is not None:
                    changed |= tighten(facts, statement[2], left.low, left.high, left.low_strict, left.high_strict)
            elif tag == "between":
                low_b, high_b = evaluate(statement[2], facts), evaluate(statement[3], facts)
                changed |= tighten(facts, statement[1], low_b.low, high_b.high, low_b.low_strict, high_b.high_strict)
            elif tag == "cmp":
                bound = evaluate(statement[3], facts)
                op = statement[1]
                if op == "le":
                    changed |= tighten(facts, statement[2], None, bound.high, False, bound.high_strict)
                elif op == "ge":
                    changed |= tighten(facts, statement[2], bound.low, None, bound.low_strict, False)
                elif op == "lt":
                    changed |= tighten(facts, statement[2], None, bound.high, False, True)
                elif op == "gt":
                    changed |= tighten(facts, statement[2], bound.low, None, True, False)
        if not changed:
            break
    return facts


def holds(statement, facts):
    if any(b.empty() for b in facts.values()):
        return False
    tag = statement[0]
    if tag == "not":
        return refuted(statement[1], facts)
    if tag == "is":
        a, b = evaluate(statement[1], facts), evaluate(statement[2], facts)
        return (a.low is not None and a.low == a.high == b.low == b.high and
                not (a.low_strict or a.high_strict or b.low_strict or b.high_strict))
    if tag == "between":
        value, low, high = (evaluate(term, facts) for term in statement[1:])
        return None not in (value.low, value.high, low.high, high.low) and low.high <= value.low and value.high <= high.low
    if tag == "cmp":
        a, b = evaluate(statement[2], facts), evaluate(statement[3], facts)
        op = statement[1]
        if op == "le":
            return a.high is not None and b.low is not None and a.high <= b.low
        if op == "ge":
            return a.low is not None and b.high is not None and a.low >= b.high
        if op == "lt":
            return a.high is not None and b.low is not None and (
                a.high < b.low or (a.high == b.low and (a.high_strict or b.low_strict)))
        if op == "gt":
            return a.low is not None and b.high is not None and (
                a.low > b.high or (a.low == b.high and (a.low_strict or b.high_strict)))
    return False


def disjoint(a, b):
    return (a.low is not None and b.high is not None and
            (a.low > b.high or (a.low == b.high and (a.low_strict or b.high_strict)))) or (
        a.high is not None and b.low is not None and
            (a.high < b.low or (a.high == b.low and (a.high_strict or b.low_strict))))


def refuted(statement, facts):
    tag = statement[0]
    if tag == "not":
        return holds(statement[1], facts)
    if tag == "is":
        return disjoint(evaluate(statement[1], facts), evaluate(statement[2], facts))
    if tag == "between":
        value, low, high = (evaluate(term, facts) for term in statement[1:])
        return disjoint(value, Bounds(low.low, high.high, False, low.low_strict, high.high_strict))
    if tag == "cmp":
        a, b = evaluate(statement[2], facts), evaluate(statement[3], facts)
        op = statement[1]
        if op == "le":
            return a.low is not None and b.high is not None and (
                a.low > b.high or (a.low == b.high and (a.low_strict or b.high_strict)))
        if op == "ge":
            return a.high is not None and b.low is not None and (
                a.high < b.low or (a.high == b.low and (a.high_strict or b.low_strict)))
        if op == "lt":
            return a.low is not None and b.high is not None and a.low >= b.high
        if op == "gt":
            return a.high is not None and b.low is not None and a.high <= b.low
    return False


def contradict(statements, links=None):
    """True when the statements cannot all hold: one negates the other, or their exact bounds clash."""
    facts = collect_facts(statements, links)
    direct = len(statements) == 2 and any(
        a[0] == "not" and same(a[1], b) for a, b in (statements, statements[::-1]))
    return direct or any(b.empty() for b in facts.values()) or any(refuted(statement, facts) for statement in statements)


class ProofChecker:
    def __init__(self, env, premises, definitions):
        self.env, self.premises, self.definitions = env, premises, definitions
        self.steps, self.deps, self.scopes = {}, {}, {}

    def fail(self, number, reason, code="FEL_PROOF_STEP"):
        raise FLError(code, f"step {number}: {reason}", word=str(number))

    def cited(self, step, number, count=None):
        cited = step.get("from", [])
        if not isinstance(cited, list) or not all(isinstance(c, int) and c in self.steps for c in cited):
            self.fail(number, "cites a step that is not an earlier step")
        if count is not None and len(cited) != count:
            self.fail(number, f"{step['rule']} needs {count} earlier step(s)")
        return cited

    def check(self, proof, statement):
        steps = proof.get("steps") if isinstance(proof, dict) else None
        if not isinstance(steps, list) or not steps:
            raise FLError("FEL_PROOF_STEP", "a proof is a non-empty list of steps")
        scope = {}
        last = None
        for position, step in enumerate(steps, 1):
            number = step.get("n", position) if isinstance(step, dict) else position
            if not isinstance(step, dict) or "rule" not in step or "statement" not in step:
                self.fail(number, "a step needs a rule and a statement")
            scope = {**scope, **step.get("vars", {})}
            target = self.env.parse(step["statement"], scope).ast
            handler = getattr(self, "rule_" + str(step["rule"]), None)
            if handler is None:
                self.fail(number, f"unknown rule {step['rule']!r}")
            self.deps[number] = handler(step, number, target, scope)
            self.steps[number], self.scopes[number] = target, dict(scope)
            last = number
        if not same(self.steps[last], statement):
            raise FLError("FEL_PROOF_GOAL", "the proof ends with a different statement than the record")
        if self.deps[last]:
            self.fail(last, "the proof still depends on an undischarged assumption")

    def dependencies(self, cited):
        return set().union(*[self.deps[c] for c in cited]) if cited else set()

    def rule_premise(self, step, number, target, scope):
        record = step.get("record")
        if record not in self.premises:
            raise FLError("FEL_PROOF_PREMISE", f"step {number} uses a record missing from from", word=str(record))
        if not same(self.premises[record], target):
            self.fail(number, "the statement differs from the premise record")
        return set()

    def definition(self, step, number):
        identifier = step.get("definition")
        if identifier not in self.definitions:
            raise FLError("FEL_PROOF_PREMISE", f"step {number} unfolds a definition missing from from", word=str(identifier))
        head = self.env.heads_by_id.get(identifier)
        if head is None or getattr(head, "ast", None) is None:
            self.fail(number, "the definition has no unfolding")
        return head

    def rule_unfold(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        if not any(same(option, target) for option in unfoldings(self.env, self.steps[cited[0]], self.definition(step, number))):
            self.fail(number, "the statement is not the cited step with that word unfolded")
        return self.dependencies(cited)

    def rule_fold(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        if not any(same(option, self.steps[cited[0]]) for option in unfoldings(self.env, target, self.definition(step, number))):
            self.fail(number, "the cited step is not this statement with that word unfolded")
        return self.dependencies(cited)

    def rule_and_intro(self, step, number, target, scope):
        cited = self.cited(step, number)
        if target[0] != "and" or len(target) - 1 != len(cited) or not all(same(p, self.steps[c]) for p, c in zip(target[1:], cited)):
            self.fail(number, "the statement is not the conjunction of the cited steps")
        return self.dependencies(cited)

    def rule_and_elim(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        source = self.steps[cited[0]]
        if source[0] != "and" or not any(same(part, target) for part in source[1:]):
            self.fail(number, "the statement is not a part of the cited conjunction")
        return self.dependencies(cited)

    def rule_or_intro(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        if target[0] != "or" or not any(same(part, self.steps[cited[0]]) for part in target[1:]):
            self.fail(number, "the cited step is not a part of the disjunction")
        return self.dependencies(cited)

    def rule_cases(self, step, number, target, scope):
        cited = self.cited(step, number)
        if len(cited) < 3 or self.steps[cited[0]][0] != "or":
            self.fail(number, "cases needs a disjunction and one implication per case")
        parts = self.steps[cited[0]][1:]
        implications = [self.steps[c] for c in cited[1:]]
        if len(parts) != len(implications) or not all(
                i[0] == "if" and same(i[1], p) and same(i[2], target) for p, i in zip(parts, implications)):
            self.fail(number, "each case must be proved to reach this statement")
        return self.dependencies(cited)

    def rule_modus_ponens(self, step, number, target, scope):
        cited = self.cited(step, number, 2)
        implication, antecedent = self.steps[cited[0]], self.steps[cited[1]]
        if implication[0] != "if" or not same(implication[1], antecedent):
            self.fail(number, "modus_ponens needs \"if P, then Q\" followed by P")
        if not same(implication[2], target):
            self.fail(number, "the statement is not what follows \"then\"")
        return self.dependencies(cited)

    def rule_assume(self, step, number, target, scope):
        return {number}

    def rule_discharge(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        assumption = step.get("assumption")
        if assumption not in self.steps or step_is_not_assumption(self.deps.get(assumption), assumption):
            self.fail(number, "discharge must name an assume step")
        if target[0] != "if" or not same(target[1], self.steps[assumption]) or not same(target[2], self.steps[cited[0]]):
            self.fail(number, "the statement must be \"if\" the assumption, \"then\" the cited step")
        return self.deps[cited[0]] - {assumption}

    def rule_instantiate(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        source = self.steps[cited[0]]
        if source[0] != "every" or len(source) != 4:
            self.fail(number, "instantiate needs an \"every\" statement")
        _, type_, name, body = source
        binding = {}
        if not unify(body, target, name, binding):
            self.fail(number, "the statement is not an instance of the cited step")
        self.check_binding(binding.get(name), body, type_, number, scope)
        return self.dependencies(cited)

    def check_binding(self, term, body, type_, number, scope):
        if term is None:
            self.fail(number, "the variable does not appear, so no term of that type is shown to exist")
        if free_variables(term) & binders(body):
            self.fail(number, "a variable in the term would be captured by a quantifier")
        if not self.env.fits(term, type_, scope):
            self.fail(number, f"the term is not {article_for(type_)} {type_}")

    def rule_generalize(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        if target[0] != "every" or len(target) != 4:
            self.fail(number, "the statement must begin with \"every\"")
        _, type_, name, body = target
        depends = self.dependencies(cited)
        if any(name in free_variables(self.steps[d]) for d in depends):
            self.fail(number, f"{name} appears in an open assumption, so it is not arbitrary")
        if self.scopes[cited[0]].get(name) != type_ or not same(body, self.steps[cited[0]]):
            self.fail(number, "the statement is not the cited step generalized")
        return depends

    def rule_witness(self, step, number, target, scope):
        cited = self.cited(step, number, 1)
        if target[0] != "some" or len(target) != 4:
            self.fail(number, "the statement must begin with \"some\"")
        _, type_, name, body = target
        binding = {}
        if not unify(body, self.steps[cited[0]], name, binding):
            self.fail(number, "the cited step is not an instance of this statement")
        self.check_binding(binding.get(name), body, type_, number, scope)
        return self.dependencies(cited)

    def rule_contradiction(self, step, number, target, scope):
        cited = self.cited(step, number)
        if not contradict([self.steps[c] for c in cited], math_links(self.env)):
            self.fail(number, "the cited steps do not contradict each other")
        return self.dependencies(cited)

    def rule_excluded_middle(self, step, number, target, scope):
        if target[0] != "or" or len(target) != 3 or target[2][0] != "not" or not same(target[1], target[2][1]):
            self.fail(number, "the statement must be \"P or not P\"")
        return set()

    def rule_compute(self, step, number, target, scope):
        cited = self.cited(step, number)
        if not holds(target, collect_facts([self.steps[c] for c in cited], math_links(self.env))):
            self.fail(number, "exact arithmetic and the math functions do not establish this statement")
        return self.dependencies(cited)

    def rule_kind(self, step, number, target, scope):
        """"X is a T" when X's own type is a T, or from "X is a S" where every S is a T."""
        cited = self.cited(step, number)
        if target[0] != "isa" or len(cited) > 1:
            self.fail(number, "kind proves \"X is a T\" from X's type or from one \"X is a S\" step")
        _, term, wanted = target
        if cited:
            source = self.steps[cited[0]]
            if source[0] != "isa" or not same(source[1], term) or not self.env.subtype(source[2], wanted):
                self.fail(number, f"the cited step does not make it {article_for(wanted)} {wanted}")
            return self.dependencies(cited)
        own = self.env.type_of(term, scope)
        if not (isinstance(own, str) and self.env.subtype(own, wanted)):
            self.fail(number, f"its type does not make it {article_for(wanted)} {wanted}")
        return set()

    def rule_substitute(self, step, number, target, scope):
        cited = self.cited(step, number, 2)
        equation, source = self.steps[cited[0]], self.steps[cited[1]]
        if equation[0] != "is":
            self.fail(number, "substitute needs an \"is\" statement first")
        if free_variables(equation) & binders(source):
            self.fail(number, "a variable in the equation would be captured by a quantifier")
        options = list(replacements(source, equation[1], equation[2]))
        options += list(replacements(source, equation[2], equation[1]))
        options += [replace_all(source, equation[1], equation[2]), replace_all(source, equation[2], equation[1])]
        if not any(same(option, target) for option in options):
            self.fail(number, "the statement is not the cited step with that substitution")
        return self.dependencies(cited)


def step_is_not_assumption(depends, number):
    return depends is None or number not in depends


# ---------------------------------------------------------------------------
# Canonical FEL printer (AST -> one exact canonical FEL sentence, minimal units)
# ---------------------------------------------------------------------------

_NON_SI_UNITS = {
    "min", "h", "bar", "atm", "Wh",
    "eV", "keV", "MeV", "GeV",
    "Ah", "mAh", "KiB", "MiB", "GiB",
}
_UNIT_ALIASES = {"bits", "bytes"}
_BASE_DIM_UNITS = ("kg", "m", "s", "A", "K", "mol", "bit")
_UNITS_BY_DIM: dict[tuple[int, ...], list[tuple[str, Fraction]]] = {}
for _uname, (_ufactor, _udim) in UNITS.items():
    if _uname in _UNIT_ALIASES:
        continue
    _UNITS_BY_DIM.setdefault(_udim, []).append((_uname, _ufactor))

_ARITH_WORD = {v: k for k, v in ARITHMETIC.items()}
_CMP_PHRASE = {"ge": "at least", "le": "at most", "gt": "greater than", "lt": "less than"}


def _exact_decimal_str(frac: Fraction) -> str | None:
    """Return exact canonical decimal (or compact scientific) string for a Fraction, or None if non-terminating."""
    if frac == 0:
        return "0"
    sign = "-" if frac < 0 else ""
    num, den = abs(frac.numerator), frac.denominator
    a = b = 0
    while den % 2 == 0:
        den //= 2
        a += 1
    while den % 5 == 0:
        den //= 5
        b += 1
    if den != 1:
        return None
    scale = max(a, b)
    digits = str(num * (2 ** (scale - a)) * (5 ** (scale - b)))
    if scale == 0:
        plain = digits
    elif len(digits) <= scale:
        plain = "0." + ("0" * (scale - len(digits))) + digits
        plain = plain.rstrip("0").rstrip(".")
    else:
        plain = digits[:-scale] + "." + digits[-scale:]
        plain = plain.rstrip("0").rstrip(".")

    # Use compact scientific notation only for extreme magnitudes (>= 6 leading zeros or >= 7 trailing zeros)
    d = Decimal(plain)
    adj = d.adjusted()
    if adj <= -6 or (scale == 0 and len(plain) - len(plain.rstrip("0")) >= 7):
        mantissa_digits = digits.rstrip("0") or "0"
        if len(mantissa_digits) == 1:
            sci = f"{sign}{mantissa_digits}e{adj}"
        else:
            sci = f"{sign}{mantissa_digits[0]}.{mantissa_digits[1:]}e{adj}"
        if Fraction(Decimal(sci)) == frac:
            return sci
    return sign + plain


def _range_distance(mag: Fraction) -> float:
    """Zero when 1 <= mag < 1000; otherwise log10 distance outside [1, 1000)."""
    import math
    if mag == 0:
        return 0.0
    val = float(mag)
    if val <= 0:
        return 1e9
    lg = math.log10(val)
    if 0.0 <= lg < 3.0:
        return 0.0
    return -lg if lg < 0.0 else lg - 3.0 + 1e-6


def format_quantity(value: Fraction, dim, offset: bool = False) -> str:
    """Format a FEL quantity deterministically using minimal canonical units (e.g. 1000 ms -> 1 s, 1 ms -> 1 ms)."""
    if offset and dim == TEMPERATURE:
        c_val = value - Fraction(27315, 100)
        num = _exact_decimal_str(c_val)
        if num is None:
            raise FLError("FEL_CANONICAL", f"cannot represent Celsius value {c_val} as exact decimal")
        return f"{num} {CELSIUS}"

    if dim == NONE:
        num = _exact_decimal_str(value)
        if num is None:
            raise FLError("FEL_CANONICAL", f"cannot represent dimensionless value {value} as exact decimal")
        return num

    candidates = _UNITS_BY_DIM.get(dim, ())
    if not candidates:
        # Fallback for compound dimensions built from positive powers of base SI units
        num = _exact_decimal_str(value)
        if num is not None and all(e >= 0 for e in dim):
            parts = []
            for base_u, exp in zip(_BASE_DIM_UNITS, dim):
                parts.extend([base_u] * exp)
            if parts:
                return f"{num} {' '.join(parts)}"
        raise FLError("FEL_CANONICAL", f"no unit available to format dimension {dim}")

    if value == 0:
        # Prefer SI base unit (factor == 1, non-special), else smallest unit name
        base = sorted(
            candidates,
            key=lambda item: (0 if item[1] == 1 else 1, 1 if item[0] in _NON_SI_UNITS else 0, len(item[0]), item[0]),
        )[0][0]
        return f"0 {base}"

    best_key = None
    best_str = None
    for uname, factor in candidates:
        scaled = value / factor
        num_str = _exact_decimal_str(scaled)
        if num_str is None:
            continue
        mag = abs(scaled)
        out_of_range = 0 if (1 <= mag < 1000) else 1
        not_int = 0 if scaled.denominator == 1 else 1
        non_si = 1 if uname in _NON_SI_UNITS else 0
        sig_len = len(num_str.lstrip("-"))
        eff_len = sig_len + (2 if non_si else 0)
        rendered = f"{num_str} {uname}"
        key = (out_of_range, not_int, eff_len, non_si, _range_distance(mag), len(rendered), uname)
        if best_key is None or key < best_key:
            best_key = key
            best_str = rendered

    if best_str is None:
        raise FLError("FEL_CANONICAL", f"cannot represent value {value} in any exact unit for dimension {dim}")
    return best_str


def canonical_fel(env, ast, *, alpha_normalize: bool = True) -> str:
    """Deterministically print a normalized FEL AST back to one canonical FEL sentence."""
    reserved = set(env.names) | free_variables(ast)
    counter = [0]

    def fresh_var(existing: str, bound_used: set[str]) -> str:
        if not alpha_normalize and VARIABLE_RE.match(existing) and existing not in reserved and existing not in bound_used:
            return existing
        while True:
            counter[0] += 1
            cand = f"V{counter[0]}"
            if cand not in reserved and cand not in bound_used:
                return cand

    def render_term(node, rename: dict[str, str]) -> tuple[str, bool]:
        """Return (text, may_capitalize_first_char)."""
        tag = node[0]
        if tag == "var":
            return rename.get(node[1], node[1]), False
        if tag == "name":
            return node[1], False
        if tag == "ref":
            return node[1], False
        if tag == "qty":
            return format_quantity(node[1], node[2], node[3]), False
        if tag in _ARITH_WORD:
            left, _ = render_term(node[1], rename)
            right, _ = render_term(node[2], rename)
            return f"the {_ARITH_WORD[tag]} of {left} and {right}", True
        if tag == "fn":
            head = env.heads_by_id[node[1]]
            arg_iter = iter(node[2:])
            parts = ["the"]
            for item in head.items:
                if isinstance(item, Slot):
                    rendered, _ = render_term(next(arg_iter), rename)
                    parts.append(rendered)
                else:
                    parts.append(item)
            return " ".join(parts), True
        raise FLError("FEL_CANONICAL", f"unsupported term node {tag!r}")

    def render_clause(node, rename: dict[str, str], bound_used: set[str]) -> tuple[str, bool]:
        """Return (text, may_capitalize_first_char)."""
        tag = node[0]
        if tag == "if":
            ante, _ = render_clause(node[1], rename, bound_used)
            if node[1][0] == "if":
                ante = f"({ante})"
            cons, _ = render_clause(node[2], rename, bound_used)
            return f"if {ante}, then {cons}", True
        if tag in ("every", "some"):
            _, tname, vname, body = node
            cname = fresh_var(vname, bound_used)
            inner, _ = render_clause(body, {**rename, vname: cname}, bound_used | {cname})
            return f"{tag} {tname} {cname}, {inner}", True
        if tag in ("and", "or"):
            pieces = []
            first_cap = False
            for idx, part in enumerate(node[1:]):
                p_text, p_cap = render_clause(part, rename, bound_used)
                wrapped = part[0] in ("and", "or", "if", "every", "some")
                if wrapped:
                    p_text = f"({p_text})"
                if idx == 0:
                    first_cap = (not wrapped) and p_cap
                pieces.append(p_text)
            return f" {tag} ".join(pieces), first_cap
        if tag == "not":
            inner, _ = render_clause(node[1], rename, bound_used)
            if node[1][0] in ("and", "or", "if", "every", "some"):
                return f"not ({inner})", True
            return f"not {inner}", True
        if tag == "atom":
            head = env.heads_by_id[node[1]]
            arg_iter = iter(node[2:])
            parts = []
            first_cap = False
            for idx, item in enumerate(head.items):
                if isinstance(item, Slot):
                    rendered, cap = render_term(next(arg_iter), rename)
                    if idx == 0:
                        first_cap = cap
                    parts.append(rendered)
                else:
                    if idx == 0:
                        first_cap = True
                    parts.append(item)
            return " ".join(parts), first_cap
        if tag == "isa":
            left, cap = render_term(node[1], rename)
            return f"{left} is {article_for(node[2])} {node[2]}", cap
        if tag == "is":
            left, cap = render_term(node[1], rename)
            right, _ = render_term(node[2], rename)
            return f"{left} is {right}", cap
        if tag == "cmp":
            left, cap = render_term(node[2], rename)
            right, _ = render_term(node[3], rename)
            return f"{left} is {_CMP_PHRASE[node[1]]} {right}", cap
        if tag == "between":
            val, cap = render_term(node[1], rename)
            lo, _ = render_term(node[2], rename)
            hi, _ = render_term(node[3], rename)
            return f"{val} is between {lo} and {hi}", cap
        raise FLError("FEL_CANONICAL", f"unsupported clause node {tag!r}")

    body, cap = render_clause(ast, {}, set())
    if cap and body:
        body = body[0].upper() + body[1:]
    return body + "."


def check_proof(env, proof, statement, premises, definitions):
    """Raise FLError unless proof derives statement from the given records."""
    ProofChecker(env, premises, definitions).check(proof, statement)


def input_examples(records, statement="", limit=3):
    """Bounded references for input help; no truth or adoption is implied."""
    words = set(re.findall(r"[a-z_]+", statement.lower())) - {"a", "an", "is", "the", "of"}
    records = list(records)
    replaced = {r.get("supersedes") for r in records if r.get("supersedes")}
    candidates = [r for r in records if r.get("form") == "fel" and r.get("id") not in replaced
                  and r.get("kind") == "definition"]
    candidates.sort(key=lambda r: (-len(words & set(re.findall(r"[a-z_]+", r["text"].lower()))), r["id"]))
    return ([{"label": "reference wording, not evidence", "record": r["id"], "text": r["text"]}
             for r in candidates[:limit]] or
            [{"label": "standalone definition example", "text": "An example device is a kind of object."}])


def main(argv=None):
    parser = argparse.ArgumentParser(description="FEL v0.1 reference verifier")
    commands = parser.add_subparsers(dest="command", required=True)
    for cmd in ("check", "canonical"):
        sub = commands.add_parser(cmd)
        sub.add_argument("definitions", help="a .jsonl file of definition records")
        sub.add_argument("statement")
        if cmd == "canonical":
            sub.add_argument("--keep-names", action="store_true", help="preserve valid bound variable names instead of alpha-normalizing to V1, V2, ...")
    args = parser.parse_args(argv)
    path = Path(args.definitions)
    if not path.is_file():
        print(f"not a file: {path}", file=sys.stderr)
        return 2
    records = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    env = Environment([r for r in records if r.get("form") == "fel"])
    try:
        parsed = env.parse(args.statement)
    except FLError as error:
        print(json.dumps({**error.as_dict(), "examples": input_examples(records, args.statement)}, indent=2, ensure_ascii=False))
        return 1
    if args.command == "canonical":
        out = canonical_fel(env, parsed.ast, alpha_normalize=not args.keep_names)
        print(json.dumps({"accepted": True, "canonical": out, "uses": sorted(parsed.uses)}, indent=2, ensure_ascii=False))
        return 0
    print(json.dumps({"accepted": True, "uses": sorted(parsed.uses)}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
