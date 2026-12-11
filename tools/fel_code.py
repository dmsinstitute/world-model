#!/usr/bin/env python3
"""Compile a WMFS/FEL world model into verifiable-software specs for interchangeable backends.

Human authors write domain types, operations, and laws in unambiguous FEL English.
This module compiles the checked FEL AST deterministically (no LLM in the spec step)
into target-language law files:

  * `lean` — standalone Lean 4 (`Spec.lean`, zero Mathlib required; ~1s check)
  * `bend` — Bend 2 (`LAWS.bend`, matching HigherOrderCO's `LAWS.bend` / `PROOF.bend` loop)

Both backends share one `SoftwareSpec` IR, embed a canonical `FEL-SPEC-SHA256` digest,
reject tampered spec files and proof-bypass tokens, and pair naturally with
`wmfs.py changes` to stop AI agents from gaming specifications by redefining terms.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from fel import DIMENSIONS, FLError, canonical_fel, ordered_arguments

STANDARD_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|unsafe|extern|implemented_by|set_option|native_decide|macro|elab|partial)\b"
)
BEND_FORBIDDEN = re.compile(r"\b(sorry|admit|cheat|unsafe)\b|\?TODO\b|@unsafe\b")

LEAN_RESERVED = {
    "at", "by", "do", "fun", "have", "if", "then", "else", "in", "let", "show", "from", "this",
    "match", "with", "Type", "Prop", "Sort", "end", "open", "where", "deriving", "instance",
    "theorem", "def", "structure", "class", "namespace", "section", "import", "axiom", "opaque",
}
BEND_RESERVED = {
    "def", "type", "case", "match", "for", "if", "else", "law", "import", "return", "let", "use",
    "Int", "Nat", "Bool", "True", "False", "List", "String",
}


class SpecError(Exception):
    pass


def _short(identifier: str, length: int = 8) -> str:
    return identifier.split(":")[-1][:length]


def _snake(word: str, reserved: set[str]) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", word).strip("_") or "item"
    if cleaned[0].isdigit() or cleaned in reserved:
        return f"f_{cleaned}"
    return cleaned


def _camel(word: str, reserved: set[str]) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", word) if p]
    name = "".join(p[:1].upper() + p[1:] for p in parts) or "Item"
    if name[0].isdigit() or name in reserved:
        return f"T{name}"
    return name


@dataclass(frozen=True)
class SpecType:
    record_id: str
    fel_name: str
    parent: str
    is_quantity: bool
    text: str


@dataclass(frozen=True)
class SpecOp:
    record_id: str
    term: str
    slots: tuple[tuple[str, str], ...]  # (slot_name, fel_type)
    result_type: str | None             # None => predicate (Prop / Bool)
    text: str


@dataclass(frozen=True)
class SpecPred:
    record_id: str
    term: str
    slots: tuple[tuple[str, str], ...]
    ast: Any
    env: Any
    text: str


@dataclass(frozen=True)
class SpecLaw:
    record_id: str
    term: str
    subkind: str
    ast: Any
    env: Any
    text: str


@dataclass
class VerifyResult:
    backend: str
    ok: bool
    ran: bool
    spec_sha256: str
    errors: list[str] = field(default_factory=list)
    axioms: list[str] = field(default_factory=list)
    problem: str | None = None
    stdout: str = ""
    stderr: str = ""

    def as_dict(self) -> dict[str, Any]:
        return {
            "backend": self.backend,
            "ok": self.ok,
            "ran": self.ran,
            "spec_sha256": self.spec_sha256,
            "errors": list(self.errors),
            "axioms": list(self.axioms),
            "problem": self.problem,
        }


@dataclass
class SoftwareSpec:
    """Backend-neutral IR extracted deterministically from a checked WMFS/FEL folder."""

    name: str
    spec_sha256: str
    types: list[SpecType]
    ops: list[SpecOp]
    preds: list[SpecPred]
    laws: list[SpecLaw]
    skipped: dict[str, str]
    type_by_name: dict[str, SpecType]
    op_by_id: dict[str, SpecOp]
    pred_by_id: dict[str, SpecPred]

    @classmethod
    def from_checker(cls, checker: Any, name: str | None = None, *, canonical: bool = False) -> "SoftwareSpec":
        records = {
            r["id"]: r
            for r in list(checker.records.values())
            if r.get("form") == "fel"
        }
        ordered: list[dict[str, Any]] = []
        done: set[str] = set()

        def visit(rid: str, path: tuple[str, ...] = ()) -> None:
            if rid in done or rid not in records or rid in path:
                return
            rec = records[rid]
            deps = sorted(set(rec.get("uses", ())) | set(rec.get("from", ())))
            for dep in deps:
                visit(dep, path + (rid,))
            done.add(rid)
            ordered.append(rec)

        for rec in sorted(records.values(), key=lambda r: (r["at"], r["id"])):
            visit(rec["id"])

        types: list[SpecType] = []
        ops: list[SpecOp] = []
        preds: list[SpecPred] = []
        laws: list[SpecLaw] = []
        skipped: dict[str, str] = {}
        type_by_name: dict[str, SpecType] = {}
        op_by_id: dict[str, SpecOp] = {}
        pred_by_id: dict[str, SpecPred] = {}
        compiled_entries: list[dict[str, Any]] = []

        for rec in ordered:
            rid = rec["id"]
            kind = rec["kind"]
            if kind != "definition":
                continue
            subkind = rec.get("subkind")
            env = checker.fel_environment(rec["at"], rec)
            if subkind == "word":
                matched_type = next(
                    (tname for tname, tid in env.type_ids.items() if tid == rid),
                    None,
                )
                if matched_type is not None:
                    parent = env.types[matched_type]
                    is_qty = env.quantity_root(matched_type) is not None
                    st = SpecType(
                        record_id=rid,
                        fel_name=matched_type,
                        parent=parent,
                        is_quantity=is_qty,
                        text=rec["text"],
                    )
                    types.append(st)
                    type_by_name[matched_type] = st
                    compiled_entries.append(
                        {"term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                        if canonical
                        else {"id": rid, "term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                    )
                    continue
                head = env.heads_by_id.get(rid)
                if head is None:
                    skipped[rid] = "named constant or non-signature word"
                    continue
                slots = tuple((s["name"], s["type"]) for s in rec.get("slots", ()))
                if head.result is None and getattr(head, "ast", None) is not None:
                    pred_ast = head.ast
                    pred_text = rec["text"]
                    if canonical:
                        canon_body = canonical_fel(env, pred_ast)
                        pred_ast = env.parse(canon_body, {s_name: s_ty for s_name, s_ty in slots}).ast
                        head_prefix = rec["text"].split(" means ", 1)[0]
                        pred_text = f"{head_prefix} means {canon_body[:-1]}."
                    sp = SpecPred(
                        record_id=rid,
                        term=rec["term"],
                        slots=slots,
                        ast=pred_ast,
                        env=env,
                        text=pred_text,
                    )
                    preds.append(sp)
                    pred_by_id[rid] = sp
                    compiled_entries.append(
                        {"term": rec.get("term"), "subkind": subkind, "text": pred_text}
                        if canonical
                        else {"id": rid, "term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                    )
                elif head.body is not None:
                    skipped[rid] = "definition body did not check"
                else:
                    so = SpecOp(
                        record_id=rid,
                        term=rec["term"],
                        slots=slots,
                        result_type=head.result,
                        text=rec["text"],
                    )
                    ops.append(so)
                    op_by_id[rid] = so
                    compiled_entries.append(
                        {"term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                        if canonical
                        else {"id": rid, "term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                    )
            elif subkind in ("assumption", "axiom"):
                if rid not in checker.fel_statements:
                    skipped[rid] = "no checked FEL statement"
                    continue
                law_ast = checker.fel_statements[rid]
                law_text = rec["text"]
                if canonical:
                    law_text = canonical_fel(env, law_ast)
                    law_ast = env.parse(law_text).ast
                laws.append(
                    SpecLaw(
                        record_id=rid,
                        term=rec.get("term") or f"law_{_short(rid)}",
                        subkind=subkind,
                        ast=law_ast,
                        env=env,
                        text=law_text,
                    )
                )
                compiled_entries.append(
                    {"term": rec.get("term"), "subkind": subkind, "text": law_text}
                    if canonical
                    else {"id": rid, "term": rec.get("term"), "subkind": subkind, "text": rec["text"]}
                )

        canonical_bytes = json.dumps(
            compiled_entries,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
        ).encode("utf-8")
        digest = hashlib.sha256(canonical_bytes).hexdigest()
        spec_name = name or (getattr(checker, "manifest", None) or {}).get("name") or "fel_spec"
        return cls(
            name=spec_name,
            spec_sha256=digest,
            types=types,
            ops=ops,
            preds=preds,
            laws=laws,
            skipped=skipped,
            type_by_name=type_by_name,
            op_by_id=op_by_id,
            pred_by_id=pred_by_id,
        )

    def domain_types(self) -> list[SpecType]:
        return [t for t in self.types if not t.is_quantity]

    def quantity_types(self) -> list[SpecType]:
        return [t for t in self.types if t.is_quantity]


def _int_literal(value: Any) -> str:
    frac = Fraction(value)
    if frac.denominator != 1:
        raise SpecError(f"non-integer literal {frac} is not supported in integer software specs")
    return str(frac.numerator)


def _strip_lean_comments(source: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ... before scanning forbidden tokens.
    no_block = re.sub(r"/-.*?-/", " ", source, flags=re.S)
    return re.sub(r"--[^\n]*", " ", no_block)


def _strip_bend_comments(source: str) -> str:
    return re.sub(r"#[^\n]*", " ", source)


class Backend:
    name: str = ""
    spec_filename: str = ""
    scaffold_filename: str = ""

    def emit_spec(self, spec: SoftwareSpec) -> str:
        raise NotImplementedError

    def emit_scaffold(self, spec: SoftwareSpec) -> str:
        raise NotImplementedError

    def verify(
        self,
        spec: SoftwareSpec,
        impl_path: Path,
        *,
        spec_path: Path | None = None,
        timeout: int = 60,
    ) -> VerifyResult:
        raise NotImplementedError


# ---------------------------------------------------------------------------
# Backend 1: Lean 4 (standalone, zero-Mathlib, ~1s check)
# ---------------------------------------------------------------------------

class LeanBackend(Backend):
    name = "lean"
    spec_filename = "Spec.lean"
    scaffold_filename = "Impl.lean"

    def _build_names(self, spec: SoftwareSpec) -> tuple[dict[str, str], dict[str, str], dict[str, str]]:
        used: set[str] = set()

        def alloc(base: str, rid: str) -> str:
            if base not in used:
                used.add(base)
                return base
            alt = f"{base}_{_short(rid, 6)}"
            used.add(alt)
            return alt

        type_names: dict[str, str] = {}
        for t in spec.types:
            type_names[t.fel_name] = alloc(_camel(t.fel_name, LEAN_RESERVED), t.record_id)

        op_names: dict[str, str] = {}
        for op in spec.ops:
            op_names[op.record_id] = alloc(_snake(op.term, LEAN_RESERVED), op.record_id)

        pred_names: dict[str, str] = {}
        for pred in spec.preds:
            pred_names[pred.record_id] = alloc(_snake(pred.term, LEAN_RESERVED), pred.record_id)

        return type_names, op_names, pred_names

    def _lean_type(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        fel_type: str,
        *,
        in_impl: bool,
    ) -> str:
        st = spec.type_by_name.get(fel_type)
        if (st is not None and st.is_quantity) or fel_type in DIMENSIONS:
            return "Int"
        if fel_type == "object":
            return "Object" if in_impl else "impl.Object"
        if fel_type not in type_names:
            raise SpecError(f"FEL kind {fel_type!r} is not declared in this software spec")
        tname = type_names[fel_type]
        return tname if in_impl else f"impl.{tname}"

    def _subtype_coercions(self, spec: SoftwareSpec) -> list[tuple[str, str]]:
        pairs: list[tuple[str, str]] = []
        for t in spec.domain_types():
            if t.parent != "object" and t.parent in spec.type_by_name and not spec.type_by_name[t.parent].is_quantity:
                pairs.append((t.fel_name, t.parent))
        return pairs

    def _coerce(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        expr: str,
        have: str,
        want: str,
    ) -> str:
        if have == want or have == "real" or want in DIMENSIONS:
            return expr
        st_want = spec.type_by_name.get(want)
        if st_want is not None and st_want.is_quantity:
            return expr
        cur = have
        while cur != want:
            st = spec.type_by_name.get(cur)
            if st is None or st.parent == "object":
                raise SpecError(f"cannot coerce {have!r} to {want!r}")
            parent = st.parent
            cname = f"{_snake(cur, LEAN_RESERVED)}_to_{_snake(parent, LEAN_RESERVED)}"
            expr = f"(impl.{cname} {expr})"
            cur = parent
        return expr

    def _kind_of(self, env: Any, node: Any, scope: dict[str, str]) -> str:
        found = env.type_of(node, scope)
        if isinstance(found, tuple) or (isinstance(found, str) and env.quantity_root(found) is not None):
            return "real"
        if found is None:
            raise SpecError(f"cannot determine type of {node!r}")
        return found

    def _emit_apply(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        op_names: dict[str, str],
        pred_names: dict[str, str],
        env: Any,
        node: Any,
        scope: dict[str, str],
    ) -> str:
        head = env.heads_by_id[node[1]]
        args = []
        for slot, arg in zip(head.record["slots"], ordered_arguments(head, node)):
            rendered = self._emit_term(spec, type_names, op_names, pred_names, env, arg, scope)
            have = self._kind_of(env, arg, scope)
            args.append(self._coerce(spec, type_names, rendered, have, slot["type"]))
        if head.id in op_names:
            fn = f"impl.{op_names[head.id]}"
            return f"({' '.join([fn] + args)})" if args else fn
        if head.id in pred_names:
            fn = pred_names[head.id]
            return f"({' '.join([fn, 'impl'] + args)})"
        raise SpecError(f"word {head.term!r} is not compiled in this software spec")

    def _emit_term(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        op_names: dict[str, str],
        pred_names: dict[str, str],
        env: Any,
        node: Any,
        scope: dict[str, str],
    ) -> str:
        tag = node[0]
        if tag == "var":
            return _snake(node[1], LEAN_RESERVED)
        if tag == "fn":
            return self._emit_apply(spec, type_names, op_names, pred_names, env, node, scope)
        if tag == "qty":
            return f"({_int_literal(node[1])} : Int)"
        if tag in ("add", "sub", "mul", "div"):
            sym = {"add": "+", "sub": "-", "mul": "*", "div": "/"}[tag]
            left = self._emit_term(spec, type_names, op_names, pred_names, env, node[1], scope)
            right = self._emit_term(spec, type_names, op_names, pred_names, env, node[2], scope)
            return f"({left} {sym} {right})"
        raise SpecError(f"unsupported term node {tag!r} for Lean software spec")

    def _emit_prop(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        op_names: dict[str, str],
        pred_names: dict[str, str],
        env: Any,
        node: Any,
        scope: dict[str, str],
    ) -> str:
        tag = node[0]
        if tag in ("and", "or"):
            op = " ∧ " if tag == "and" else " ∨ "
            return "(" + op.join(
                self._emit_prop(spec, type_names, op_names, pred_names, env, p, scope)
                for p in node[1:]
            ) + ")"
        if tag == "not":
            return f"(¬{self._emit_prop(spec, type_names, op_names, pred_names, env, node[1], scope)})"
        if tag == "if":
            ant = self._emit_prop(spec, type_names, op_names, pred_names, env, node[1], scope)
            con = self._emit_prop(spec, type_names, op_names, pred_names, env, node[2], scope)
            return f"({ant} → {con})"
        if tag in ("every", "some"):
            _, tname, vname, body = node
            v_ident = _snake(vname, LEAN_RESERVED)
            lt = self._lean_type(spec, type_names, tname, in_impl=False)
            inner = self._emit_prop(spec, type_names, op_names, pred_names, env, body, {**scope, vname: tname})
            q = "∀" if tag == "every" else "∃"
            return f"({q} {v_ident} : {lt}, {inner})"
        if tag == "atom":
            return self._emit_apply(spec, type_names, op_names, pred_names, env, node, scope)
        if tag == "is":
            left = self._emit_term(spec, type_names, op_names, pred_names, env, node[1], scope)
            right = self._emit_term(spec, type_names, op_names, pred_names, env, node[2], scope)
            return f"({left} = {right})"
        if tag == "cmp":
            sym = {"le": "≤", "ge": "≥", "lt": "<", "gt": ">"}[node[1]]
            left = self._emit_term(spec, type_names, op_names, pred_names, env, node[2], scope)
            right = self._emit_term(spec, type_names, op_names, pred_names, env, node[3], scope)
            return f"({left} {sym} {right})"
        if tag == "between":
            val = self._emit_term(spec, type_names, op_names, pred_names, env, node[1], scope)
            lo = self._emit_term(spec, type_names, op_names, pred_names, env, node[2], scope)
            hi = self._emit_term(spec, type_names, op_names, pred_names, env, node[3], scope)
            return f"({lo} ≤ {val} ∧ {val} ≤ {hi})"
        raise SpecError(f"unsupported proposition node {tag!r} for Lean software spec")

    def emit_spec(self, spec: SoftwareSpec) -> str:
        type_names, op_names, pred_names = self._build_names(spec)
        lines = [
            f"-- Generated from FEL world model {spec.name!r} by tools/fel_code.py (backend: lean).",
            "-- Do not edit this file; edit the FEL records and regenerate.",
            f"-- FEL-SPEC-SHA256: {spec.spec_sha256}",
            "",
            "namespace FelSpec",
            "",
            "/-- Concrete implementation interface derived from FEL kinds and operations. -/",
            "structure Impl where",
        ]
        for t in spec.domain_types():
            lines.append(f"  -- {t.text}")
            lines.append(f"  {type_names[t.fel_name]} : Type")
        for child, parent in self._subtype_coercions(spec):
            cname = f"{_snake(child, LEAN_RESERVED)}_to_{_snake(parent, LEAN_RESERVED)}"
            lines.append(f"  {cname} : {type_names[child]} → {type_names[parent]}")
        for op in spec.ops:
            lines.append(f"  -- {op.text}")
            arg_types = [self._lean_type(spec, type_names, s_ty, in_impl=True) for _, s_ty in op.slots]
            ret_type = (
                "Prop"
                if op.result_type is None
                else self._lean_type(spec, type_names, op.result_type, in_impl=True)
            )
            sig = " → ".join(arg_types + [ret_type])
            lines.append(f"  {op_names[op.record_id]} : {sig}")
        if not spec.domain_types() and not spec.ops:
            lines.append("  unit : Unit := ()")

        lines.append("")
        for pred in spec.preds:
            lines.append(f"-- {pred.text}")
            scope = {s_name: s_ty for s_name, s_ty in pred.slots}
            binders = "".join(
                f" ({_snake(s_name, LEAN_RESERVED)} : {self._lean_type(spec, type_names, s_ty, in_impl=False)})"
                for s_name, s_ty in pred.slots
            )
            body = self._emit_prop(spec, type_names, op_names, pred_names, pred.env, pred.ast, scope)
            lines.append(f"def {pred_names[pred.record_id]} (impl : Impl){binders} : Prop :=")
            lines.append(f"  {body}")
            lines.append("")

        lines.append("/-- Laws that every conforming implementation must mechanically prove. -/")
        lines.append("structure Laws (impl : Impl) : Prop where")
        used_laws: set[str] = set()
        for law in spec.laws:
            lname = _snake(law.term, LEAN_RESERVED)
            if lname in used_laws:
                lname = f"{lname}_{_short(law.record_id, 6)}"
            used_laws.add(lname)
            prop_str = self._emit_prop(spec, type_names, op_names, pred_names, law.env, law.ast, {})
            lines.append(f"  -- {law.text}")
            lines.append(f"  {lname} : {prop_str}")
        if not spec.laws:
            lines.append("  trivial_law : True")

        lines.extend(["", "end FelSpec", ""])
        return "\n".join(lines)

    def emit_scaffold(self, spec: SoftwareSpec) -> str:
        type_names, op_names, _ = self._build_names(spec)
        lines = [
            f"-- Implementation & proof scaffold for FEL world model {spec.name!r}.",
            f"-- FEL-SPEC-SHA256: {spec.spec_sha256}",
            "import Spec",
            "",
            "open FelSpec",
            "",
            "def impl : Impl := {",
        ]
        for t in spec.domain_types():
            lines.append(f"  {type_names[t.fel_name]} := Unit -- TODO: replace with concrete type")
        for child, parent in self._subtype_coercions(spec):
            cname = f"{_snake(child, LEAN_RESERVED)}_to_{_snake(parent, LEAN_RESERVED)}"
            lines.append(f"  {cname} := fun x => x -- TODO")
        for op in spec.ops:
            params = " ".join(_snake(s_name, LEAN_RESERVED) for s_name, _ in op.slots)
            lines.append(f"  {op_names[op.record_id]} := fun {params} => sorry -- TODO: implement")
        lines.extend([
            "}",
            "",
            "theorem proof : Laws impl := {",
        ])
        used_laws: set[str] = set()
        for law in spec.laws:
            lname = _snake(law.term, LEAN_RESERVED)
            if lname in used_laws:
                lname = f"{lname}_{_short(law.record_id, 6)}"
            used_laws.add(lname)
            lines.append(f"  -- {law.text}")
            lines.append(f"  {lname} := by sorry")
        lines.append("}")
        lines.append("")
        return "\n".join(lines)

    def verify(
        self,
        spec: SoftwareSpec,
        impl_path: Path,
        *,
        spec_path: Path | None = None,
        timeout: int = 60,
    ) -> VerifyResult:
        expected_spec = self.emit_spec(spec)
        errors: list[str] = []

        if spec_path is not None:
            if not spec_path.is_file():
                return VerifyResult(self.name, False, False, spec.spec_sha256,
                                    errors=[f"E_SPEC_MISSING: {spec_path} does not exist"])
            if spec_path.read_text(encoding="utf-8") != expected_spec:
                return VerifyResult(self.name, False, False, spec.spec_sha256,
                                    errors=["E_SPEC_MISMATCH: Spec.lean differs from the FEL world model"])

        if not impl_path.is_file():
            return VerifyResult(self.name, False, False, spec.spec_sha256,
                                errors=[f"E_IMPL_MISSING: {impl_path} does not exist"])

        impl_src = impl_path.read_text(encoding="utf-8")
        cleaned = _strip_lean_comments(impl_src)
        bad = sorted(set(LEAN_FORBIDDEN.findall(cleaned)))
        if bad:
            return VerifyResult(
                self.name, False, False, spec.spec_sha256,
                errors=[f"E_FORBIDDEN_TOKEN: implementation contains disallowed token(s): {', '.join(bad)}"],
            )

        lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if not Path(lean_bin).is_file():
            return VerifyResult(
                self.name, False, False, spec.spec_sha256,
                problem="lean binary not found; install Lean 4 via elan",
            )

        # Strip standalone `import Spec` so we can verify in a single fast `lean` invocation.
        impl_body = re.sub(r"(?m)^\s*import\s+Spec\s*$", "", impl_src)
        combined = (
            expected_spec
            + "\n-- === BEGIN IMPLEMENTATION ===\n"
            + impl_body
            + "\n-- === FEL VERIFICATION HARNESS ===\n"
            + "def _fel_verified_impl : FelSpec.Impl := impl\n"
            + "theorem _fel_verified_laws : FelSpec.Laws _fel_verified_impl := proof\n"
            + "#print axioms _fel_verified_laws\n"
        )

        with tempfile.TemporaryDirectory(prefix="fel_code_lean_") as tmp:
            check_file = Path(tmp) / "Verify.lean"
            check_file.write_text(combined, encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, str(check_file)],
                capture_output=True,
                text=True,
                timeout=timeout,
            )

        axioms: list[str] = []
        m = re.search(r"'_fel_verified_laws'\s+depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
        if m:
            axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        extra_axioms = [a for a in axioms if a not in STANDARD_LEAN_AXIOMS]

        if proc.returncode != 0:
            errors.append(proc.stdout.strip() or proc.stderr.strip() or f"lean exited {proc.returncode}")
        if extra_axioms:
            errors.append(f"E_EXTRA_AXIOMS: proof depends on disallowed axiom(s): {', '.join(extra_axioms)}")

        return VerifyResult(
            backend=self.name,
            ok=(proc.returncode == 0 and not extra_axioms),
            ran=True,
            spec_sha256=spec.spec_sha256,
            errors=errors,
            axioms=axioms,
            stdout=proc.stdout,
            stderr=proc.stderr,
        )


# ---------------------------------------------------------------------------
# Backend 2: Bend 2 (`LAWS.bend` + `PROOF.bend`)
# ---------------------------------------------------------------------------

class BendBackend(Backend):
    name = "bend"
    spec_filename = "LAWS.bend"
    scaffold_filename = "PROOF.bend"

    def _build_names(self, spec: SoftwareSpec) -> tuple[dict[str, str], dict[str, str], dict[str, str]]:
        used: set[str] = set()

        def alloc(base: str, rid: str) -> str:
            if base not in used:
                used.add(base)
                return base
            alt = f"{base}_{_short(rid, 6)}"
            used.add(alt)
            return alt

        type_names = {t.fel_name: alloc(_camel(t.fel_name, BEND_RESERVED), t.record_id) for t in spec.types}
        op_names = {op.record_id: alloc(_snake(op.term, BEND_RESERVED), op.record_id) for op in spec.ops}
        pred_names = {p.record_id: alloc(_snake(p.term, BEND_RESERVED), p.record_id) for p in spec.preds}
        return type_names, op_names, pred_names

    def _bend_type(self, spec: SoftwareSpec, type_names: dict[str, str], fel_type: str) -> str:
        st = spec.type_by_name.get(fel_type)
        if (st is not None and st.is_quantity) or fel_type in DIMENSIONS:
            return "Nat"
        if fel_type == "object":
            return "Impl.Object"
        if fel_type not in type_names:
            raise SpecError(f"FEL kind {fel_type!r} is not declared in this software spec")
        return f"Impl.{type_names[fel_type]}"

    def _nat_literal(self, value: Fraction) -> str:
        val = _int_literal(value)
        if val.startswith("-"):
            raise SpecError(f"Bend 2 Nat backend does not support negative literal {val}")
        return f"{val}n"

    def _infer_term_type(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        env: Any,
        node: Any,
        var_types: dict[str, str],
    ) -> str:
        tag = node[0]
        if tag == "var":
            return var_types.get(node[1], "Nat")
        if tag == "fn":
            head = env.heads_by_id[node[1]]
            op_map = {op.record_id: op.result_type for op in spec.ops}
            if head.id in op_map:
                res = op_map[head.id]
            else:
                res = getattr(head, "result", None) or getattr(head, "result_type", None)
            if res is None:
                return "Bool"
            return self._bend_type(spec, type_names, res)
        if tag in ("qty", "add", "sub", "mul", "div"):
            return "Nat"
        return "Nat"

    def _emit_term(
        self,
        spec: SoftwareSpec,
        op_names: dict[str, str],
        pred_names: dict[str, str],
        env: Any,
        node: Any,
    ) -> str:
        tag = node[0]
        if tag == "var":
            return _snake(node[1], BEND_RESERVED)
        if tag == "fn":
            head = env.heads_by_id[node[1]]
            args = [self._emit_term(spec, op_names, pred_names, env, a) for a in ordered_arguments(head, node)]
            if head.id in op_names:
                return f"Impl.{op_names[head.id]}({', '.join(args)})"
            if head.id in pred_names:
                return f"{pred_names[head.id]}({', '.join(args)})"
            raise SpecError(f"word {head.term!r} is not compiled in this software spec")
        if tag == "qty":
            return self._nat_literal(node[1])
        if tag in ("add", "sub", "mul", "div"):
            fn = {"add": "Nat.add", "sub": "Nat.sub", "mul": "Nat.mul", "div": "Nat.div"}[tag]
            left = self._emit_term(spec, op_names, pred_names, env, node[1])
            right = self._emit_term(spec, op_names, pred_names, env, node[2])
            return f"{fn}({left}, {right})"
        raise SpecError(f"unsupported term node {tag!r} for Bend 2 software spec")

    def _fold_bool_bin(self, fn: str, items: list[str]) -> str:
        acc = items[-1]
        for item in reversed(items[:-1]):
            acc = f"{fn}({item}, {acc})"
        return acc

    def _emit_bool(
        self,
        spec: SoftwareSpec,
        op_names: dict[str, str],
        pred_names: dict[str, str],
        env: Any,
        node: Any,
    ) -> str:
        tag = node[0]
        if tag == "and":
            return self._fold_bool_bin(
                "Bool.and",
                [self._emit_bool(spec, op_names, pred_names, env, p) for p in node[1:]],
            )
        if tag == "or":
            return self._fold_bool_bin(
                "Bool.or",
                [self._emit_bool(spec, op_names, pred_names, env, p) for p in node[1:]],
            )
        if tag == "not":
            return f"Bool.not({self._emit_bool(spec, op_names, pred_names, env, node[1])})"
        if tag == "if":
            ant = self._emit_bool(spec, op_names, pred_names, env, node[1])
            con = self._emit_bool(spec, op_names, pred_names, env, node[2])
            return f"Bool.or(Bool.not({ant}), {con})"
        if tag == "atom":
            head = env.heads_by_id[node[1]]
            args = [self._emit_term(spec, op_names, pred_names, env, a) for a in ordered_arguments(head, node)]
            if head.id in pred_names:
                return f"{pred_names[head.id]}({', '.join(args)})"
            if head.id in op_names:
                return f"Impl.{op_names[head.id]}({', '.join(args)})"
            raise SpecError(f"word {head.term!r} is not compiled in this software spec")
        if tag == "is":
            left = self._emit_term(spec, op_names, pred_names, env, node[1])
            right = self._emit_term(spec, op_names, pred_names, env, node[2])
            return f"Nat.is_eq({left}, {right})"
        if tag == "cmp":
            fn = {"le": "Nat.is_le", "ge": "Nat.is_ge", "lt": "Nat.is_lt", "gt": "Nat.is_gt"}[node[1]]
            left = self._emit_term(spec, op_names, pred_names, env, node[2])
            right = self._emit_term(spec, op_names, pred_names, env, node[3])
            return f"{fn}({left}, {right})"
        if tag == "between":
            val = self._emit_term(spec, op_names, pred_names, env, node[1])
            lo = self._emit_term(spec, op_names, pred_names, env, node[2])
            hi = self._emit_term(spec, op_names, pred_names, env, node[3])
            return f"Bool.and(Nat.is_le({lo}, {val}), Nat.is_le({val}, {hi}))"
        raise SpecError(f"unsupported boolean proposition node {tag!r} for Bend 2 software spec")

    def _has_quantifier(self, node: Any, prop_preds: set[str], env: Any) -> bool:
        if not isinstance(node, tuple) or not node:
            return False
        tag = node[0]
        if tag in ("every", "some"):
            return True
        if tag == "atom":
            head = env.heads_by_id.get(node[1])
            return bool(head is not None and head.id in prop_preds)
        return any(self._has_quantifier(child, prop_preds, env) for child in node[1:])

    def _has_object_eq(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        env: Any,
        node: Any,
        var_types: dict[str, str],
    ) -> bool:
        if not isinstance(node, tuple) or not node:
            return False
        if node[0] == "is":
            ty = self._infer_term_type(spec, type_names, env, node[1], var_types)
            return ty != "Nat"
        return any(self._has_object_eq(spec, type_names, env, c, var_types) for c in node[1:])

    def _emit_prop_type(
        self,
        spec: SoftwareSpec,
        type_names: dict[str, str],
        op_names: dict[str, str],
        pred_names: dict[str, str],
        prop_preds: set[str],
        env: Any,
        node: Any,
        var_types: dict[str, str] | None = None,
    ) -> str:
        """Emit a Bend 2 Type proposition (compatible with bend 2.0.40 --verdict)."""
        vt_map = dict(var_types or {})
        needs_prop = self._has_quantifier(node, prop_preds, env) or self._has_object_eq(spec, type_names, env, node, vt_map)
        if not needs_prop:
            if isinstance(node, tuple) and node[0] == "is":
                lhs = self._emit_term(spec, op_names, pred_names, env, node[1])
                rhs = self._emit_term(spec, op_names, pred_names, env, node[2])
                ty = self._infer_term_type(spec, type_names, env, node[1], vt_map)
                return f"{{{lhs} == {rhs} : {ty}}}"
            b = self._emit_bool(spec, op_names, pred_names, env, node)
            return f"{{{b} == True{{}} : Bool}}"
        tag = node[0]
        if tag == "is":
            lhs = self._emit_term(spec, op_names, pred_names, env, node[1])
            rhs = self._emit_term(spec, op_names, pred_names, env, node[2])
            ty = self._infer_term_type(spec, type_names, env, node[1], vt_map)
            return f"{{{lhs} == {rhs} : {ty}}}"
        if tag == "every":
            _, tname, vname, body = node
            vt = self._bend_type(spec, type_names, tname)
            vn = _snake(vname, BEND_RESERVED)
            vt_map[vname] = vt
            inner = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, body, vt_map)
            return f"(@+{vn}: {vt} -> {inner})"
        if tag == "some":
            _, tname, vname, body = node
            vt = self._bend_type(spec, type_names, tname)
            vn = _snake(vname, BEND_RESERVED)
            vt_map[vname] = vt
            inner = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, body, vt_map)
            return f"(&+{vn}: {vt} -> {inner})"
        if tag == "if":
            ant = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, node[1], vt_map)
            con = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, node[2], vt_map)
            return f"({ant} -> {con})"
        if tag == "and":
            parts = [
                self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, p, vt_map)
                for p in node[1:]
            ]
            return "(" + " & ".join(parts) + ")"
        if tag == "or":
            parts = [
                self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, p, vt_map)
                for p in node[1:]
            ]
            return "(" + " | ".join(parts) + ")"
        if tag == "not":
            if isinstance(node[1], tuple) and node[1][0] == "is":
                lhs = self._emit_term(spec, op_names, pred_names, env, node[1][1])
                rhs = self._emit_term(spec, op_names, pred_names, env, node[1][2])
                ty = self._infer_term_type(spec, type_names, env, node[1][1], vt_map)
                return f"{{{lhs} != {rhs} : {ty}}}"
            inner = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, node[1], vt_map)
            return f"({inner} -> Empty)"
        if tag == "iff":
            lhs = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, node[1], vt_map)
            rhs = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, env, node[2], vt_map)
            return f"(({lhs} -> {rhs}) & ({rhs} -> {lhs}))"
        if tag == "atom":
            head = env.heads_by_id[node[1]]
            args = [self._emit_term(spec, op_names, pred_names, env, a) for a in ordered_arguments(head, node)]
            return f"{pred_names[head.id]}({', '.join(args)})"
        raise SpecError(f"unsupported propositional node {tag!r} for Bend 2 software spec")

    def _flatten_and(self, node: Any) -> list[Any]:
        if isinstance(node, tuple) and node[0] == "and":
            out: list[Any] = []
            for part in node[1:]:
                out.extend(self._flatten_and(part))
            return out
        return [node]

    def _peel_quantifiers(self, node: Any) -> tuple[list[tuple[str, str]], Any]:
        quants: list[tuple[str, str]] = []
        cur = node
        while isinstance(cur, tuple) and cur[0] == "every":
            _, tname, vname, body = cur
            quants.append((vname, tname))
            cur = body
        return quants, cur

    def _peel_implications(self, node: Any) -> tuple[list[Any], Any]:
        hyps: list[Any] = []
        cur = node
        while isinstance(cur, tuple) and cur[0] == "if":
            hyps.append(cur[1])
            cur = cur[2]
        return hyps, cur

    def _prop_preds(self, spec: SoftwareSpec) -> set[str]:
        prop_preds: set[str] = set()
        for pred in spec.preds:
            if self._has_quantifier(pred.ast, prop_preds, pred.env):
                prop_preds.add(pred.record_id)
        return prop_preds

    def emit_spec(self, spec: SoftwareSpec) -> str:
        type_names, op_names, pred_names = self._build_names(spec)
        prop_preds = self._prop_preds(spec)
        lines = [
            f"# Generated from FEL world model {spec.name!r} by tools/fel_code.py (backend: bend).",
            "# Do not edit this file; edit the FEL records and regenerate.",
            f"# FEL-SPEC-SHA256: {spec.spec_sha256}",
            "",
            "import Base",
            "import ./Impl.bend as Impl",
            "",
            "# Expected module `Impl` interface (./Impl.bend):",
        ]
        for t in spec.domain_types():
            lines.append(f"#   type {type_names[t.fel_name]} is Data   # {t.text}")
        for op in spec.ops:
            sig = ", ".join(f"+{_snake(sn, BEND_RESERVED)}: {self._bend_type(spec, type_names, st)}" for sn, st in op.slots)
            ret = "Bool" if op.result_type is None else self._bend_type(spec, type_names, op.result_type)
            lines.append(f"#   def {op_names[op.record_id]}({sig}) -> {ret}")
        lines.append("")

        for pred in spec.preds:
            lines.append(f"# {pred.text}")
            var_types = {sn: self._bend_type(spec, type_names, st) for sn, st in pred.slots}
            params = ", ".join(
                f"+{_snake(sn, BEND_RESERVED)}: {self._bend_type(spec, type_names, st)}"
                for sn, st in pred.slots
            )
            if pred.record_id in prop_preds:
                body = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, pred.env, pred.ast, var_types)
                lines.append(f"def {pred_names[pred.record_id]}({params}) -> Type:")
                lines.append(f"  {body}")
            else:
                body = self._emit_bool(spec, op_names, pred_names, pred.env, pred.ast)
                lines.append(f"def {pred_names[pred.record_id]}({params}) -> Bool:")
                lines.append(f"  {body}")
            lines.append("")

        used_laws: set[str] = set()
        for law in spec.laws:
            lname = _snake(law.term, BEND_RESERVED)
            if lname in used_laws:
                lname = f"{lname}_{_short(law.record_id, 6)}"
            used_laws.add(lname)
            quants, rest = self._peel_quantifiers(law.ast)
            raw_hyps, concl = self._peel_implications(rest)
            var_types = {vn: self._bend_type(spec, type_names, tn) for vn, tn in quants}
            hyps: list[Any] = []
            for h in raw_hyps:
                if self._has_quantifier(h, prop_preds, law.env) or self._has_object_eq(spec, type_names, law.env, h, var_types):
                    hyps.extend(self._flatten_and(h))
                else:
                    hyps.append(h)

            lines.append(f"# {law.text}")
            lines.append(f"law {lname}:")
            for vname, tname in quants:
                lines.append(f"  for +{_snake(vname, BEND_RESERVED)}: {self._bend_type(spec, type_names, tname)}")
            for i, hyp in enumerate(hyps):
                hyp_ty = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, law.env, hyp, var_types)
                lines.append(f"  for h{i}: {hyp_ty}")

            concl_ty = self._emit_prop_type(spec, type_names, op_names, pred_names, prop_preds, law.env, concl, var_types)
            lines.append(f"  {concl_ty}")
            lines.append("")

        return "\n".join(lines)

    def emit_scaffold(self, spec: SoftwareSpec) -> str:
        type_names, _, _ = self._build_names(spec)
        prop_preds = self._prop_preds(spec)
        lines = [
            f"# Proof scaffold for FEL world model {spec.name!r} (Bend 2).",
            f"# FEL-SPEC-SHA256: {spec.spec_sha256}",
            "# Run `bend PROOF.bend --verdict` to verify every law in LAWS.bend.",
            "",
            "import Base",
            "import ./Impl.bend as Impl",
            "import ./LAWS.bend as Laws",
            "",
        ]
        used_laws: set[str] = set()
        for law in spec.laws:
            lname = _snake(law.term, BEND_RESERVED)
            if lname in used_laws:
                lname = f"{lname}_{_short(law.record_id, 6)}"
            used_laws.add(lname)
            quants, rest = self._peel_quantifiers(law.ast)
            raw_hyps, _ = self._peel_implications(rest)
            var_types = {vn: self._bend_type(spec, type_names, tn) for vn, tn in quants}
            hyps: list[Any] = []
            for h in raw_hyps:
                if self._has_quantifier(h, prop_preds, law.env) or self._has_object_eq(spec, type_names, law.env, h, var_types):
                    hyps.extend(self._flatten_and(h))
                else:
                    hyps.append(h)
            params = [_snake(v, BEND_RESERVED) for v, _ in quants] + [f"h{i}" for i in range(len(hyps))]
            lines.append(f"# {law.text}")
            lines.append(f"def Laws.{lname}({', '.join(params)}):")
            lines.append("  # Replace with structural proof matching LAWS.bend")
            lines.append("  {==}")
            lines.append("")
        return "\n".join(lines)

    def verify(
        self,
        spec: SoftwareSpec,
        impl_path: Path,
        *,
        spec_path: Path | None = None,
        timeout: int = 60,
    ) -> VerifyResult:
        expected_spec = self.emit_spec(spec)
        if spec_path is not None:
            if not spec_path.is_file():
                return VerifyResult(self.name, False, False, spec.spec_sha256,
                                    errors=[f"E_SPEC_MISSING: {spec_path} does not exist"])
            if spec_path.read_text(encoding="utf-8") != expected_spec:
                return VerifyResult(self.name, False, False, spec.spec_sha256,
                                    errors=["E_SPEC_MISMATCH: LAWS.bend differs from the FEL world model"])

        if not impl_path.is_file():
            return VerifyResult(self.name, False, False, spec.spec_sha256,
                                errors=[f"E_IMPL_MISSING: {impl_path} does not exist"])

        cleaned = _strip_bend_comments(impl_path.read_text(encoding="utf-8"))
        bad = sorted(set(BEND_FORBIDDEN.findall(cleaned)))
        if bad:
            return VerifyResult(
                self.name, False, False, spec.spec_sha256,
                errors=[f"E_FORBIDDEN_TOKEN: proof contains disallowed token(s): {', '.join(bad)}"],
            )
        # Also check Impl.bend next to PROOF.bend for @unsafe / cheat tokens if present.
        sibling_impl = impl_path.parent / "Impl.bend"
        if sibling_impl.is_file():
            bad_impl = sorted(set(BEND_FORBIDDEN.findall(_strip_bend_comments(sibling_impl.read_text(encoding="utf-8")))))
            if bad_impl:
                return VerifyResult(
                    self.name, False, False, spec.spec_sha256,
                    errors=[f"E_FORBIDDEN_TOKEN: Impl.bend contains disallowed token(s): {', '.join(bad_impl)}"],
                )

        bend_bin = shutil.which("bend") or str(Path.home() / ".bend" / "bin" / "bend")
        if not Path(bend_bin).is_file():
            return VerifyResult(
                self.name, False, False, spec.spec_sha256,
                problem="bend binary not found; install from https://bend-lang.com/install.sh",
            )

        resolved_impl = impl_path.resolve()
        flag = "--verdict" if os.environ.get("FEL_BEND_VERDICT") == "on" else "--check-only"
        proc = subprocess.run(
            [bend_bin, resolved_impl.name, flag],
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=str(resolved_impl.parent),
        )
        combined = f"{proc.stdout}\n{proc.stderr}"
        ok = proc.returncode == 0 and "ALL PROOFS CHECK" in combined and "SOME PROOFS FAIL" not in combined
        errors = []
        if not ok:
            errors.append(proc.stdout.strip() or proc.stderr.strip() or f"bend exited {proc.returncode}")
        return VerifyResult(
            backend=self.name,
            ok=ok,
            ran=True,
            spec_sha256=spec.spec_sha256,
            errors=errors,
            stdout=proc.stdout,
            stderr=proc.stderr,
        )


BACKENDS: dict[str, Backend] = {
    "lean": LeanBackend(),
    "bend": BendBackend(),
}


def get_backend(name: str) -> Backend:
    if name not in BACKENDS:
        raise SpecError(f"unknown backend {name!r}; expected one of {', '.join(sorted(BACKENDS))}")
    return BACKENDS[name]


def run_cli(args: Any, checker: Any) -> int:
    spec = SoftwareSpec.from_checker(checker, canonical=bool(getattr(args, "canonical", False)))
    targets = list(BACKENDS) if args.backend == "both" else [args.backend]

    if args.verify:
        if len(targets) != 1:
            print("--verify requires a single backend (lean or bend)", flush=True)
            return 2
        backend = get_backend(targets[0])
        res = backend.verify(
            spec,
            Path(args.verify),
            spec_path=Path(args.spec_file) if args.spec_file else None,
        )
        if args.json:
            print(json.dumps(res.as_dict(), indent=2))
        else:
            status = "VERIFIED" if res.ok else ("UNRUN" if not res.ran else "REJECTED")
            print(f"{status} [{res.backend}] spec_sha256={res.spec_sha256[:12]}")
            if res.axioms:
                print(f"axioms: {', '.join(res.axioms)}")
            if res.problem:
                print(f"problem: {res.problem}")
            for err in res.errors:
                print(err)
        return 0 if res.ok else 1

    if args.out_dir:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        written = {}
        for name in targets:
            backend = get_backend(name)
            spec_file = out_dir / backend.spec_filename
            spec_file.write_text(backend.emit_spec(spec), encoding="utf-8")
            written[name] = str(spec_file)
            if args.scaffold:
                scaf_file = out_dir / backend.scaffold_filename
                scaf_file.write_text(backend.emit_scaffold(spec), encoding="utf-8")
                written[f"{name}_scaffold"] = str(scaf_file)
        if args.json:
            print(json.dumps({"spec_sha256": spec.spec_sha256, "written": written}, indent=2))
        else:
            for k, v in written.items():
                print(f"wrote {k}: {v}")
        return 0

    if len(targets) != 1:
        print("use --out-dir DIR when --backend both", flush=True)
        return 2
    backend = get_backend(targets[0])
    text = backend.emit_scaffold(spec) if args.scaffold else backend.emit_spec(spec)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    else:
        print(text, end="")
    return 0
