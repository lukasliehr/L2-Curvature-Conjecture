import Lean

/-!
Check `Showcase_WithProofs.lean` against `Showcase.lean`. Every constant of the statement file must
occur in the file with proofs, with the same type and the same value. The two theorems are the only
exception. Their types must agree, and only they may use `sorry` in the statement file. Private
constants, here the syntax of the notations, have the name of the file in their names. They are
skipped, and a statement that used one of them would differ. If the variable `CURVATURE_AXIOMS` is
set, the axioms of the two proofs are collected from the terms of all constants on which they
depend. Only the three standard axioms are allowed.
-/

open Lean

private def theorems : Array Name :=
  #[`BoundedL2Curvature.bounded_L2_curvature, `BoundedL2Curvature.bounds_on_given_development]

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def load (module : Name) : IO (Environment × Array ConstantInfo) := do
  let env ← importModules #[{ module }] {}
  let some i := env.header.moduleNames.idxOf? module | throw (.userError s!"{module} is missing")
  let infos ← env.header.moduleData[i]!.constNames.mapM fun n => do
    let some c := env.find? n | throw (.userError s!"could not read {n}")
    return c
  return (env, infos)

private def sameRule (a b : RecursorRule) : Bool :=
  a.ctor == b.ctor && a.nfields == b.nfields && a.rhs == b.rhs

/-- Equality of two constants, including the values. -/
private def same (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && match a, b with
  | .defnInfo a, .defnInfo b => a.value == b.value && a.safety == b.safety
  | .thmInfo a, .thmInfo b => a.value == b.value
  | .opaqueInfo a, .opaqueInfo b => a.value == b.value && a.isUnsafe == b.isUnsafe
  | .inductInfo a, .inductInfo b => a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.ctors == b.ctors && a.all == b.all && a.isUnsafe == b.isUnsafe
  | .ctorInfo a, .ctorInfo b => a.induct == b.induct && a.cidx == b.cidx &&
      a.numParams == b.numParams && a.numFields == b.numFields
  | .recInfo a, .recInfo b => a.k == b.k && a.rules.length == b.rules.length &&
      (a.rules.zip b.rules).all fun (x,y) => sameRule x y
  | _, _ => false

/-- The axioms in the closure of the given constants, read from the types and values. -/
private def axioms (env : Environment) (start : Array Name) : IO (Array Name × Nat) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := start
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (.userError s!"could not read {n}")
    if c.isAxiom then found := found.push n
    if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
    for m in c.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
  return (found.qsort Name.lt, seen.size)

run_cmd do
  let (_, stated) ← load `Showcase
  let (env, proved) ← load `Showcase_WithProofs
  let table : Std.HashMap Name ConstantInfo := proved.foldl (fun t c => t.insert c.name c) {}
  for t in theorems do
    unless stated.any (·.name == t) do throwError "{t} is not stated"
  let compared := stated.filter fun a => !isPrivateName a.name
  for a in compared do
    if a.isAxiom then throwError "{a.name} is an axiom"
    let some b := table[a.name]? | throwError "{a.name} is missing in the file with proofs"
    if theorems.contains a.name then
      unless a.isTheorem && b.isTheorem && a.levelParams == b.levelParams && a.type == b.type do
        throwError "{a.name} has another statement in the file with proofs"
    else
      if a.getUsedConstantsAsSet.contains `sorryAx then throwError "{a.name} uses sorry"
      unless same a b do throwError "{a.name} differs in the file with proofs"
  for b in proved do
    if b.isAxiom then throwError "{b.name} is an axiom"
  logInfo m!"{compared.size} constants of the statement agree with the file with proofs \
    ({stated.size - compared.size} private ones skipped)"
  if (← IO.getEnv "CURVATURE_AXIOMS").isSome then
    for t in theorems do
      let (found,count) ← axioms env #[t]
      unless found.all allowed.contains do throwError "{t} depends on {found}"
      logInfo m!"{t} depends on {count} constants and on the axioms {found}"
