module

public import Lean.Replay
public import Lean

@[expose] public section

/-!
Replay the modular development in dependency order. Load the external
libraries into a separate environment and pass the project declarations
to the same kernel replay function that leanchecker uses. Adapted
from the Apache-2.0 Alweiss–Farhangi v4 Lean certificate, Replay.lean.
-/

open Lean

def projectModule (m : Name) : Bool :=
  (`PCoeff).isPrefixOf m || (`PMix).isPrefixOf m ||
    (`IET).isPrefixOf m || (`Mixing).isPrefixOf m || m == `Palomar.Solution

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `PMix, importAll := true }, { module := `PCoeff, importAll := true },
    { module := `Palomar.Solution, importAll := true }] {}
  let mut external : Array Import := #[]
  let mut mods := #[]
  for m in full.header.moduleNames, data in full.header.moduleData do
    if projectModule m then
      mods := mods.push (m, data)
      for i in data.imports do
        if !projectModule i.module && !external.any (fun j => j.module == i.module) then
          external := external.push { module := i.module }
  let base ← importModules external {}
  if base.header.moduleNames.any projectModule then
    throw <| IO.userError "A project module was present before replay"
  let mut env := base.toKernelEnv
  let mut count := 0
  let mut skipped := 0
  for (m, data) in mods do
    let mut batch := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Match Lean.Kernel.Environment.replay for compiler-only implementations.
        unless ci.name.toString.endsWith "._unsafe_rec" ||
            ci.name.toString.endsWith ".ctorIdx._impl" do
          throw <| IO.userError s!"Unexpected non-kernel declaration {ci.name}"
        IO.println s!"Compiler implementation excluded from kernel replay: {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom declaration {ci.name} in {m}"
      batch := batch.insert ci.name ci
    env ← env.replay batch
    count := count + batch.size
  for n in [`PMix.theoremA,
      `PMix.Lebesgue.theoremA_completed,
      `PMix.Fixed.theoremB,
      `PMix.Fixed.equalityB,
      `PMix.Lebesgue.theoremB_completed,
      `PMix.Lebesgue.theoremB_pressure_completed,
      `PMix.Fixed.theoremC,
      `PMix.Lebesgue.theoremC_completed,
      `PMix.Fixed.Prism.explicitConstant,
      `PMix.Submission.theoremA,
      `PMix.Submission.theoremB,
      `PMix.Submission.theoremC] do
    if (env.find? n).isNone then
      throw <| IO.userError s!"Missing replay target {n}"
  unless mods.size == 5481 && count > 0 do
    throw <| IO.userError s!"Unexpected module count: {mods.size}"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
