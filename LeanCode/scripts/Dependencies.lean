import Lean
import Curvature

/-!
List declarations and their direct project dependencies, including private
helpers and generated declarations. Project references in types and bodies
are extracted from the environment of the built root.
-/

open Lean

private def dependencyGroup (start stop : Nat) : Elab.Command.CommandElabM String := do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut lines := #[]
  for mod in modules.extract start stop, data in env.header.moduleData.extract start stop do
    unless (`Curvature).isPrefixOf mod do continue
    lines := lines.push ("module\t" ++ mod.toString ++ "\n")
    for name in data.constNames do
      let some ci := env.find? name | throwError "could not read {name}"
      let deps := ci.getUsedConstantsAsSet.toArray.filter fun n =>
        match env.getModuleIdxFor? n with
        | some i => (`Curvature).isPrefixOf modules[i.toNat]!
        | none => false
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("dependencies", toJson (deps.map Name.toString)),
        ("theorem", toJson ci.isTheorem)]
      lines := lines.push ("decl\t" ++ row.compress ++ "\n")
  return String.join lines.toList

-- Run every group against the same immutable environment and emit results in
-- import order. Any failed group stops report generation.
run_cmd do
  -- Direct file output avoids formatting the entire dependency graph as
  -- a single elaborator diagnostic. The checker supplies a fresh path.
  let path := (← IO.getEnv "CURVATURE_DEPENDENCIES").getD ".lake/build/curvature-rows.tsv"
  let out ← IO.FS.Handle.mk path .write
  let header := (← getEnv).header
  unless header.moduleNames.size == header.moduleData.size do
    throwError "inconsistent module table"
  let count := header.moduleNames.size
  let chunk := 48
  let mut tasks := #[]
  for start in [0:count:chunk] do
    let run ← Elab.Command.wrapAsync
      (fun _ : Unit => dependencyGroup start (min count (start + chunk))) none
    tasks := tasks.push (← EIO.asTask (run ()))
  for task in tasks do
    match task.get with
    | .ok rows => out.putStr rows
    | .error e => throw e
  out.flush
