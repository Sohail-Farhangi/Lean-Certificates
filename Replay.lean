import Lean.Replay
import Lean

/-!
Replay the modular development in dependency order. Load the external
libraries into a separate environment and pass the project declarations
to the same kernel replay function that leanchecker uses. Adapted
from the Apache-2.0 Alweiss–Farhangi v4 Lean certificate, Replay.lean.
-/

open Lean

def projectModule (m : Name) : Bool :=
  (`IET).isPrefixOf m || (`Mixing).isPrefixOf m || (`Palomar).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `Palomar.Solution, importAll := true }] {}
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
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom declaration {ci.name} in {m}"
      batch := batch.insert ci.name ci
    env ← env.replay batch
    count := count + batch.size
  for n in [`IET.StatementA, `IET.theoremA, `IET.solve, `IET.solve_partition,
      `IET.statementA_iff_ordinary, `IET.commensurable, `IET.orientation_cover,
      `IET.OneLetter.no_decay_of_chart, `IET.Boundary.matrix_boundary_of_returns,
      `IET.QuotientLine.boundary_subquotient, `IET.Coefficient.transport_obstruction,
      `IET.Extraction.clock_obstruction, `IET.Strip.cutoffs, `IET.Endpoint.Rows.matrix] do
    if (env.find? n).isNone then
      throw <| IO.userError s!"Missing replay target {n}"
  unless mods.size == 421 && count > 0 do
    throw <| IO.userError s!"Unexpected module count: {mods.size}"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
