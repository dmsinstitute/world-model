# RH/GRH Lean 4 Proof — WMFS Architectural Spine & Simplification Map

A machine-indexed, dependency-grounded map of the November 20, 2026 Alpöge & Claude Lean 4 formalization of the Riemann Hypothesis and Generalized Riemann Hypothesis (`alpo.ge`, Lean `v4.33.1`), built with **WMFS** to help mathematicians **audit** and **radically simplify** the 17.4-million-line proof.

## Verification boundary (read first)
- **Lean 4's kernel** (independently replayed by MIT Math & the Lean community) verifies the mathematical proofs.
- **This WMFS map** statically indexes all `175,187` `.lean` files from `lean.tar.gz` and extracts exact module paths, line numbers, unfolded Lean type definitions, transitive dependency cones, the exact dominator tree, and the 0-axiom count.
- **Plain-English summaries** are informal guides paired directly alongside the verbatim Lean code so experts can verify or correct any node in seconds.

## Key structural findings from indexing all 175,187 files
| Metric | Exact count |
| --- | --- |
| Total `.lean` files | `175,187` (`174,721` / `99.7%` reachable from `Main`) |
| Total lines of Lean | `17,374,215` (`17,325,129` reachable) |
| Declarations | `1,044,329` (`777,336` theorems, `211,353` defs, `34,156` lemmas, `8,230` structures) |
| Custom `axiom` declarations | **`0`** |
| Wired classical literature theorems | **`185`** (in `EveryCharacterOfLiteratureOfVWin.lean`, all discharged with 0 axioms) |

### Why the proof is 17.3M lines — and where to cut first
1. **86.6% (`15,010,766` lines) is shared foundational machinery** imported by both `VwinOfRow` and `EveryCharacterOfLiteratureOfVWin`.
2. **`Development.AbelianVarietyTheory` alone is 46.8% of the entire proof (`8,101,185` lines / `98,791` files)** — pulled in primarily to discharge Arakelov / Bost-slope covolume estimates (`topCovolSlim2_use_alt_alt` → `CovolumeBoundOfX`) and geometric realizations of Galois representations (`Row0b`).
3. **Top single-module exclusive cuts (Dominator Tree):**
   - `RowSrc` (`GaloisRepresentationsOfThetaLift` → `WeightOneGeometricRealization`): **`992,056` exclusive lines**
   - `TopMainZj` (`WindowBoundOfLiteratureLevel`): **`768,608` exclusive lines**
   - `RiemannHypothesisOfEveryCharacter` (`CovolumeOfSlimAndHyp`): **`729,467` exclusive lines**
   - `TopCovolSlim2Use` (`GoodTowerVolumeTheoremAlt`): **`523,475` exclusive lines**

## Files in this folder
- `index.html` — self-contained interactive explorer (open directly in any browser or host on GitHub Pages):
  - **Architectural Spine**: 21 top-level milestones with **unfolded Lean definitions** and upstream/downstream highlighting
  - **Simplification Cuts**: exact Dominator Tree bottlenecks + 4-engine overlap breakdown
  - **185 Literature Theorems Audit**: searchable table of all 185 discharged classical theorems with verbatim Lean type definitions and transitive cone sizes
  - **Codebase Pillars**: line/file breakdown of the top 25 reachable subsystems
- `wmfs.json`, `definitions/spine.jsonl`, `hypotheses.jsonl` — valid WMFS v0.2 world model (`python3 tools/wmfs.py check RH_WM` → `ACCEPTED`)
- `../RH_WM.study.md` — topological study-order rendering (`python3 tools/wmfs_study.py RH_WM`)
