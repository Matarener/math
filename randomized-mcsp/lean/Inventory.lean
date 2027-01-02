import Lean
import MCSPAudit

/- Generate one JSON record per audited theorem directly from the imported environment.
   Run with lake env lean Inventory.lean after building the library. -/
open Lean Meta

set_option pp.deepTerms true in
run_meta do
  let env ← getEnv
  let input ← IO.FS.readFile "Axioms.lean"
  for line in input.splitOn "\n" do
    if !line.startsWith "#print axioms " then continue
    let key := (line.drop 14).trim.toName
    let some (.thmInfo thm) := env.find? key | throwError "expected theorem {key}"
    let some i := env.getModuleIdxFor? key | throwError "missing module {key}"
    let mod := env.header.moduleNames[i.toNat]!
    let type ← ppExpr thm.type
    IO.println (Json.compress (Json.mkObj [
      ("name", toJson key.toString), ("module", toJson mod.toString),
      ("type", toJson (type.pretty 94))]))
