#!/usr/bin/env python3
"""Extract full unfolded Lean definitions for:
  1. All core novel-proof spine definitions & capstone theorems
  2. All ~185 wired classical literature theorems in EveryCharacterOfLiteratureOfVWin.lean
     (both their type definition body AND their proving module + transitive cone size).
"""
import json, re, sqlite3, tarfile, time
from collections import defaultdict, deque
from pathlib import Path
import os
RH_ARCHIVE = Path(os.environ.get("RH_ARCHIVE", "rh_archive"))

DB_PATH = (RH_ARCHIVE / "index.sqlite")
TAR_PATH = (RH_ARCHIVE / "lean.tar.gz")
ECL_PATH = RH_ARCHIVE / (
    "spine_files/lean/src/"
    "Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/"
    "ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean"
)
OUT_PATH = (RH_ARCHIVE / "deep_extract.json")


def grab_block(text: str, line_no: int, max_lines: int = 35, max_chars: int = 2400) -> str:
    """Extract a Lean declaration starting at 1-indexed line_no until the next top-level decl or blank-separated block."""
    lines = text.splitlines()
    idx = max(0, line_no - 1)
    # Include preceding doc comment /-- ... -/ if immediately above
    start = idx
    if start > 0 and lines[start - 1].strip().endswith("-/"):
        j = start - 1
        while j >= 0 and not lines[j].strip().startswith("/--") and idx - j < 15:
            j -= 1
        if j >= 0 and lines[j].strip().startswith("/--"):
            start = j

    out = []
    total_chars = 0
    for k in range(start, min(len(lines), idx + max_lines)):
        ln = lines[k]
        if k > idx and re.match(
            r"^(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
            r"(?:theorem|lemma|def|abbrev|structure|class|inductive|axiom|end|section|namespace)\b",
            ln,
        ):
            break
        out.append(ln)
        total_chars += len(ln) + 1
        if total_chars >= max_chars:
            out.append("  -- ... (truncated)")
            break
    return "\n".join(out).rstrip()


def main():
    t0 = time.time()
    conn = sqlite3.connect(str(DB_PATH))
    cur = conn.cursor()

    # Load module sizes & import graph for transitive cone calculation
    mods = {m: l for m, l in cur.execute("SELECT mod, lines FROM modules")}
    adj = defaultdict(list)
    for s, d in cur.execute("SELECT src, dst FROM imports"):
        if d in mods:
            adj[s].append(d)

    cone_cache = {}
    def cone(root):
        if not root or root not in mods:
            return 0, 0
        if root in cone_cache:
            return cone_cache[root]
        seen = {root}
        q = deque([root])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        res = (len(seen), sum(mods[m] for m in seen))
        cone_cache[root] = res
        return res

    # Helper to find a declaration in sqlite by short name / suffix
    def find_decl(full_ident: str, prefer_kinds=None):
        clean = full_ident.strip().lstrip("(").rstrip(")").split()[0]
        clean = clean.replace("_root_.", "")
        short = clean.split(".")[-1]
        rows = cur.execute(
            "SELECT mod, kind, name, line, sig FROM decls WHERE name = ? OR name LIKE ?",
            (clean, f"%.{short}"),
        ).fetchall()
        if not rows:
            rows = cur.execute(
                "SELECT mod, kind, name, line, sig FROM decls WHERE name = ?",
                (short,),
            ).fetchall()
        if not rows:
            return None
        if prefer_kinds:
            pref = [r for r in rows if r[1] in prefer_kinds]
            if pref:
                rows = pref
        # Prefer exact suffix match on dotted name
        exact = [r for r in rows if r[2] == clean or clean.endswith("." + r[2]) or r[2].endswith("." + short)]
        chosen = exact[0] if exact else rows[0]
        return {"mod": chosen[0], "kind": chosen[1], "name": chosen[2], "line": chosen[3], "sig": chosen[4]}

    # 1. Core spine targets to unpack
    CORE_TARGETS = [
        ("def_statements", "Statements", "RiemannZetaZerosOnLine"),
        ("def_every_character", "Development.AutomorphicArithmetic.CharacterBoxes.EveryCharacter", "EveryCharacter"),
        ("def_is_rec_t", "Development.AutomorphicArithmetic.Foundations.LocalLanglands.IsRecTOfIsRec", "IsRecT"),
        ("def_tlift_k", "Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.ThetaParseval.HalfIndexLattices.TLiftK", "TLiftK"),
        ("def_row0b", "Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TypeConditions.WeightsConjBis", "Row0b"),
        ("def_base_change_n", "Development.WeilBound.RepresentationTheoryGL.ArchimedeanBaseChange.ArchimedeanBaseChangeProof.BaseChangeIsobaricNOf", "IsBaseChangeN"),
        ("def_vwin", "Development.AutomorphicArithmetic.CharacterBoxes.ExistsPageN", "VWin"),
        ("def_open_lit", "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin", "OpenLiteratureStatements"),
        ("def_topg", "Development.AutomorphicArithmetic.CharacterBoxes.ZeroFreeAllOfTopG", "zeroFreeAll_of_topG"),
        ("eng_tlift_k", "Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.ThetaParseval.ThetaKernels.TLiftK", "tLiftK"),
        ("eng_row_src", "Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc", "galoisLocalGlobalStrong_recParameter"),
        ("eng_rec_t", "Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCentralUnits.RecTExists", "recTExists"),
        ("eng_base_change", "Development.AutomorphicArithmetic.Foundations.BaseChangeIdentities.DefiniteNHolds", "baseChangeN"),
        ("eng_vwin", "Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.VwinOfRow", "vwin_of_row"),
        ("eng_vwin_join", "Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TopMainZj", "automorphic_window_of_inputs"),
        ("thm_plug_all", "Development.AutomorphicArithmetic.CharacterBoxes.EveryCharacter", "plugAll"),
        ("thm_every_char_lit", "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin", "every_character_of_literature_of_vWin"),
        ("thm_main_conclusion", "Development.AutomorphicArithmetic.CharacterBoxes.MainConclusion", "everyCharacter"),
        ("thm_crit_line", "Formalism.GammaFactorNonvanishing.CritLine", "critLine"),
        ("thm_main", "Main", "riemannHypothesis"),
        ("lit_covol_bost", "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopCovolSlim2Use", "topCovolSlim2_use_alt_alt"),
    ]

    core_records = {}
    needed_mods = set()
    for key, mod, suf in CORE_TARGETS:
        row = cur.execute(
            "SELECT mod, kind, name, line, sig FROM decls WHERE mod=? AND (name=? OR name LIKE ?) LIMIT 1",
            (mod, suf, f"%.{suf}"),
        ).fetchone()
        if row:
            core_records[key] = {"mod": row[0], "kind": row[1], "name": row[2], "line": row[3], "sig": row[4]}
            needed_mods.add(row[0])
        else:
            core_records[key] = {"mod": mod, "kind": "module", "name": suf, "line": 1, "sig": ""}
            needed_mods.add(mod)

    # 2. Parse all 185 wired literature theorems from EveryCharacterOfLiteratureOfVWin.lean
    ecl_text = ECL_PATH.read_text()
    wired = re.findall(
        r"^theorem\s+(UpperTheory\.LiteratureTheorems\.[A-Za-z0-9_\x27]+)\s*\([^)]*\)\s*:\s*([^\n]+)\s*:=\s*\n\s*([^\n]+)",
        ecl_text,
        re.MULTILINE,
    )
    lit_items = []
    for w_name, w_type, w_body in wired:
        t_clean = w_type.strip()
        b_clean = w_body.strip()
        # Extract primary type ident (handle conjunctions / parens)
        t_ident = re.match(r"[(]*([A-Za-z0-9_.'₂]+)", t_clean)
        t_ident = t_ident.group(1) if t_ident else t_clean
        b_ident = re.match(r"[(]*([A-Za-z0-9_.'₂]+)", b_clean)
        b_ident = b_ident.group(1) if b_ident else b_clean

        type_decl = find_decl(t_ident, prefer_kinds=("def", "structure", "abbrev", "class"))
        proof_decl = find_decl(b_ident, prefer_kinds=("theorem", "lemma", "def"))

        if type_decl:
            needed_mods.add(type_decl["mod"])
        c_files, c_lines = cone(proof_decl["mod"]) if proof_decl else (0, 0)

        lit_items.append({
            "wire_name": w_name.split(".")[-1],
            "type_expr": t_clean,
            "type_short": t_ident.split(".")[-1],
            "proof_expr": b_clean[:180],
            "type_decl": type_decl,
            "proof_decl": proof_decl,
            "cone_files": c_files,
            "cone_lines": c_lines,
        })

    print(f"Resolved {len(lit_items)} literature theorems; scanning tar.gz for {len(needed_mods)} unique modules...")

    # Map mod -> expected tar path
    path_to_mod = {f"lean/src/{m.replace('.', '/')}.lean": m for m in needed_mods}
    mod_texts = {}
    with tarfile.open(TAR_PATH, "r:gz") as tf:
        for m in tf:
            p = m.name.lstrip("./")
            if p in path_to_mod:
                mod_texts[path_to_mod[p]] = tf.extractfile(m).read().decode("utf-8", "replace")

    print(f"Extracted {len(mod_texts)}/{len(needed_mods)} module texts in {time.time()-t0:.1f}s")

    # Attach unfolded Lean code blocks
    for key, rec in core_records.items():
        txt = mod_texts.get(rec["mod"], "")
        if key == "def_statements":
            rec["code"] = txt.strip()
        elif key == "thm_main":
            rec["code"] = txt.strip()
        elif txt:
            rec["code"] = grab_block(txt, rec["line"], max_lines=45, max_chars=3000)
        else:
            rec["code"] = rec["sig"]

    for item in lit_items:
        td = item["type_decl"]
        if td and td["mod"] in mod_texts:
            item["type_code"] = grab_block(mod_texts[td["mod"]], td["line"], max_lines=28, max_chars=1800)
        else:
            item["type_code"] = td["sig"] if td else item["type_expr"]

    out = {"core": core_records, "literature": lit_items}
    OUT_PATH.write_text(json.dumps(out, indent=2))
    print(f"Saved {OUT_PATH} ({OUT_PATH.stat().st_size:,} bytes) in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
