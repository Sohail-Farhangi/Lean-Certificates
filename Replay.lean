import Lean.Replay
import Lean

/-!
Replay the modular development in dependency order. Load the external
libraries into a separate environment and pass the project declarations
to the same kernel replay function that leanchecker uses. The challenge
statements are never imported.
-/

open Lean

def projectModule (m : Name) : Bool :=
  (`NilBohr).isPrefixOf m || m == `Palomar.Solution

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `Palomar.Solution }] {}
  let mut external : Array Import := #[]
  let mut mods := #[]
  for m in full.header.moduleNames, data in full.header.moduleData do
    if m == `Palomar.Challenge then
      throw <| IO.userError "Challenge statements in the proof imports"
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
            ci.name == `NilBohr.SpecialGP.ctorIdx._impl do
          throw <| IO.userError s!"Unexpected non-kernel declaration {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom declaration {ci.name} in {m}"
      batch := batch.insert ci.name ci
    env ← env.replay batch
    count := count + batch.size
  for n in [`NilBohr.Submission.corollary_4_5, `NilBohr.Submission.partition_failure,
      `NilBohr.Paper.theorem_4_1, `NilBohr.HKM.finite_order] do
    if (env.find? n).isNone then
      throw <| IO.userError s!"Missing replay target {n}"
  unless mods.size == 226 && count == 3801 && skipped == 17 do
    throw <| IO.userError "Replay counts differ from the pinned certificate"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
