import Lean

open Lean

/-- The modules `lake build` checks. Each loads alone, since several define `main` -/
def modules : List Name := [`SymLiveness, `Fairness, `Examples, `Models, `Search, `Check, `Orbit,
  `CompactGeo, `CompilerSoundness, `LirGrowth, `LirTrapParity, `PackedAbi, `RankedBfs,
  `SafetyCert, `StateLayout, `TemporalAttribution]

/-- Lean's own foundations. `sorryAx` and the compiler-trusting axioms are not among them -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def audit (module : Name) : IO Nat := do
  let env ← importModules #[{ module }] {}
  let some index := env.getModuleIdx? module | throw (IO.userError s!"{module} is not loaded")
  let names := env.header.moduleData[index.toNat]!.constNames
  for name in names do
    let some info := env.find? name | continue
    if info matches .axiomInfo _ then throw (IO.userError s!"{module} declares the axiom {name}")
    let (used, _) ← (collectAxioms name : CoreM _).toIO { fileName := "", fileMap := default } { env }
    for axiomName in used do
      unless allowed.contains axiomName do
        throw (IO.userError s!"{name} depends on {axiomName}")
  return names.size

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  for module in modules do
    IO.println s!"{module}: {← audit module} declarations"
