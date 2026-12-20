import Lean
import Curvature

/-!
Report constants from project modules, including generated and private constants.
Lean's axiom collector follows the type and body, including imported proofs.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := env.header.moduleNames
  for mod in modules, data in env.header.moduleData do
    unless (`Curvature).isPrefixOf mod do continue
    IO.println ("module\t" ++ mod.toString)
    for name in data.constNames do
      let some ci := env.find? name | throwError "could not read {name}"
      let axs ← collectAxioms name
      if ci.isAxiom || axs.any (fun ax => !allowed.contains ax) then
        throwError "unexpected axiom or dependency in {name}: {axs}"
      let deps := ci.getUsedConstantsAsSet.toArray.filter fun n =>
        match env.getModuleIdxFor? n with
        | some i => (`Curvature).isPrefixOf modules[i.toNat]!
        | none => false
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("axioms", toJson (axs.map Name.toString)),
        ("dependencies", toJson (deps.map Name.toString)),
        ("theorem", toJson ci.isTheorem)]
      IO.println ("decl\t" ++ row.compress)
