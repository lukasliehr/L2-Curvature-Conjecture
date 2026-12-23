import Lean
import Curvature

/-!
List all modules and declarations of the library, including private and generated ones. The list is
written to the file that the variable `CURVATURE_DECLARATIONS` names.
-/

open Lean

run_cmd do
  let some path ← IO.getEnv "CURVATURE_DECLARATIONS" | throwError "Name the output file"
  let out ← IO.FS.Handle.mk path .write
  let env ← getEnv
  unless env.header.moduleNames.size == env.header.moduleData.size do
    throwError "inconsistent module table"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Curvature).isPrefixOf mod do continue
    out.putStrLn s!"module\t{mod}"
    for name in data.constNames do
      let some c := env.find? name | throwError "could not read {name}"
      out.putStrLn s!"{if c.isTheorem then "theorem" else "other"}\t{mod}\t{name}"
  out.flush
