import Lean.Replay
import Lean

/-!
Replay the modular development in dependency order. Load the external
libraries into a separate environment and pass the project declarations
to the same kernel replay function that leanchecker uses. Both the proposition definitions in
Palomar.Challenge and the proofs in Palomar.Solution are replayed. Adapted
from the Apache-2.0 Alweiss–Farhangi v4 Lean certificate, Replay.lean.
-/

open Lean

def projectModule (m : Name) : Bool :=
  (`Glasner).isPrefixOf m || (`NilBohr).isPrefixOf m || (`Katznelson).isPrefixOf m || (`Palomar).isPrefixOf m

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
  for n in [`Katznelson.Glasner.glasner,
      `Katznelson.Submission.solution,
      `Katznelson.Tower.real_word,
      `Katznelson.Tower.hit_simple,
      `Katznelson.finite_sphere,
      `Katznelson.Glasner.stable_reducer,
      `Katznelson.Glasner.smooth,
      `Katznelson.Glasner.weave_cont,
      `Katznelson.Glasner.signal,
      `Katznelson.Glasner.clock,
      `Katznelson.Glasner.glue,
      `Katznelson.Glasner.bridge,
      `Katznelson.Glasner.advance,
      `Katznelson.Glasner.ladder,
      `Katznelson.Glasner.Ladder.apart,
      `Katznelson.Glasner.Ladder.held,
      `Katznelson.Glasner.Ladder.free,
      `Katznelson.Glasner.Ladder.converge,
      `Katznelson.Glasner.graph_closed,
      `Katznelson.Glasner.aut_complete,
      `Katznelson.Glasner.hull_polish,
      `Katznelson.Glasner.dense_powers,
      `Katznelson.Glasner.Ladder.simultaneous,
      `Katznelson.Glasner.Ladder.no_characters,
      `Katznelson.Glasner.Ladder.act_cont] do
    if (env.find? n).isNone then
      throw <| IO.userError s!"Missing replay target {n}"
  unless mods.size == 199 && count > 0 do
    throw <| IO.userError "Replay counts differ from the pinned certificate"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
