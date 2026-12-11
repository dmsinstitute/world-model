import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Aesop
import FEL.Attr

/-!
# FEL core

What every world model compiled from FEL (Formal English Language) builds on.

* Kinds of things are structures extending `FEL.Object`, so "a motor is a kind of actuator" is a definition,
  never an axiom.
* Quantities are real numbers in SI units; the FEL checker has already checked their dimensions.
* Assumptions, observations and claims are named propositions. A conclusion takes the ones it rests on as
  hypotheses, so trusting a reading or a frame is always explicit and the environment stays consistent.
-/

namespace FEL

/-- Every FEL thing is an object; each kind of thing extends this. -/
structure Object where
  id : Nat
deriving Inhabited

/-- A WMFS record mentioned by its id inside a statement. -/
opaque record : String → Object

end FEL

/-- Unfold FEL meanings, then try exact arithmetic and logic. -/
macro "fel_auto" : tactic => `(tactic| (
  try simp only [fel_def] at *
  try norm_num at *
  first
  | done
  | linarith
  | tauto
  | aesop
  | (exfalso; linarith)))

open Lean Elab Command Meta in
/-- Print one line of JSON saying which `fel_` hypotheses, axioms and constants a theorem's proof uses. -/
elab "#fel_report " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some info := (← getEnv).find? name | throwError "unknown constant {name}"
  let axioms ← liftCoreM <| collectAxioms name
  let (hypotheses, constants) ← liftTermElabM do
    match info.value? (allowOpaque := true) with
    | none => pure (#[], #[])
    | some value =>
      let constants := value.getUsedConstants.map (·.toString)
      lambdaTelescope value fun xs body => do
        let mut found := #[]
        for x in xs do
          let user := (← x.fvarId!.getUserName).toString
          if user.startsWith "fel_" && body.containsFVar x.fvarId! then
            found := found.push user
        pure (found, constants)
  let json := Json.mkObj [("theorem", toJson name.toString), ("hypotheses", toJson hypotheses),
    ("axioms", toJson (axioms.map (·.toString))), ("constants", toJson constants)]
  logInfo m!"FEL_REPORT {json.compress}"
