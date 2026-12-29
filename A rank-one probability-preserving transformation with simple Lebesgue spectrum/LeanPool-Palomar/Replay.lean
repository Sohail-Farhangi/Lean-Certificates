module

public import Lean
public import Lean.Replay

@[expose] public section

/-!
# Recheck the proof in a fresh kernel environment

Only external dependencies are loaded into the base environment.
The challenge cannot participate in this replay. Every local module
must bring at least one declaration, and every proof module must be
accounted for. Adapted from the Apache-2.0 replay tools in the
Sohail-Farhangi/Lean-Certificates repository.
-/

open Lean

def proofModules : Array Name := #[
  `OAI.Analysis.Littlewood.ProductProbability,
  `OAI.Analysis.Littlewood.Nibble,
  `OAI.Analysis.Littlewood.Matching,
  `OAI.Analysis.Littlewood.Averages,
  `OAI.Analysis.Littlewood.FiniteRank,
  `OAI.Analysis.Littlewood.Chunks,
  `OAI.Analysis.Littlewood.DependentMoments,
  `OAI.Analysis.Littlewood.SlotGraph,
  `OAI.Analysis.Littlewood.SlotParameters,
  `OAI.Analysis.Littlewood.IntervalPacking,
  `OAI.Analysis.Littlewood.BinaryPacket,
  `OAI.Analysis.Littlewood.Curvature,
  `OAI.Analysis.Littlewood.Cutoff,
  `OAI.Analysis.Littlewood.Gaussian,
  `OAI.Analysis.Littlewood.QuadraticTail,
  `OAI.Analysis.Littlewood.Spreading,
  `OAI.Analysis.Littlewood.SamplingTail,
  `OAI.Analysis.Littlewood.SamplingEnergy,
  `OAI.Analysis.Littlewood.ModeSampling,
  `OAI.Analysis.Littlewood.BlockSampling,
  `RankOne.Data,
  `RankOne.Trial,
  `RankOne.Labels,
  `RankOne.Round,
  `RankOne.Modulate,
  `RankOne.Spread,
  `RankOne.Modes,
  `RankOne.Sample,
  `RankOne.Finite,
  `RankOne.Band,
  `RankOne.Recipe,
  `RankOne.Weighted,
  `RankOne.Change,
  `RankOne.Haar,
  `RankOne.Target,
  `RankOne.Cyclic,
  `RankOne.Dense,
  `RankOne.Space,
  `RankOne.Periodic,
  `RankOne.Average,
  `RankOne.Limit,
  `RankOne.Tower,
  `RankOne.Windows,
  `RankOne.Rank,
  `RankOne.Indicators,
  `RankOne.Koopman,
  `RankOne.Bases,
  `RankOne.Total,
  `RankOne.Ergodicity,
  `RankOne.Link,
  `RankOne.Gram,
  `RankOne.Extension,
  `RankOne.Equivalence,
  `RankOne.UnitCircle,
  `RankOne.Orbit,
  `RankOne,
  `Palomar.Solution
]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let sol ← importModules (proofModules.map fun m => { module := m, importAll := true }) {}
  let mut ext : Array Import := #[]
  let mut found : NameSet := {}
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Nat := 0
  let mut repeated : Nat := 0
  for m in sol.header.moduleNames, data in sol.header.moduleData do
    if m == `Palomar.Challenge then
      throw (IO.userError "Unexpected import of the challenge")
    if proofModules.contains m then
      found := found.insert m
      for i in data.imports do
        if !proofModules.contains i.module && !ext.any (fun j => j.module == i.module) then
          ext := ext.push { module := i.module }
      if data.constants.isEmpty then throw (IO.userError s!"Empty proof module {m}")
      for ci in data.constants do
        if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
        if ci.isUnsafe || ci.isPartial then
          -- Lean's kernel replay omits compiler implementations.
          unless ci.name.toString.endsWith "._unsafe_rec" ||
                 ci.name.toString.endsWith ".ctorIdx._impl" do
            throw (IO.userError s!"Unexpected non-kernel declaration {ci.name}")
          skipped := skipped + 1
          continue
        if let some prev := entries[ci.name]? then
          -- Separate modules can generate the same equation theorem.
          -- Count it once only when the proof and statement coincide.
          match prev, ci with
          | .thmInfo a, .thmInfo b =>
            unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
              throw (IO.userError s!"Conflicting equation theorem {ci.name}")
            repeated := repeated + 1
          | _, _ => throw (IO.userError s!"Duplicate definition {ci.name}")
        else
          entries := entries.insert ci.name ci
    else if (`RankOne).isPrefixOf m || (`OAI).isPrefixOf m || (`Palomar).isPrefixOf m then
      throw (IO.userError s!"Unlisted project module {m}")
  for m in proofModules do
    unless found.contains m do throw (IO.userError s!"Missing proof module {m}")
  let base ← importModules ext {}
  for m in base.allImportedModuleNames do
    if proofModules.contains m || m == `Palomar.Challenge then
      throw (IO.userError s!"Project module already present before replay: {m}")
  for (n, _) in entries.toList do
    if base.contains n then throw (IO.userError s!"Unexpected pre-existing declaration {n}")
  let result ← base.toKernelEnv.replay entries
  for n in [`RankOne.finite, `RankOne.Recipe.realize, `RankOne.Recipe.Realization.rank_one,
      `RankOne.Recipe.Realization.ergodic, `RankOne.Recipe.Realization.equivalence,
      `RankOne.circle_pres, `RankOne.model_iff_orbit, `RankOne.theorem_1_1, `RankOne.Submission.theorem_1_1] do
    unless (result.find? n).isSome do throw (IO.userError s!"Replay omitted {n}")
  IO.println s!"Proof modules checked = {proofModules.size}"
  IO.println s!"Kernel replay passed for {entries.size} declarations."
  IO.println s!"Repeated copies of identical theorems: {repeated}."
  IO.println s!"Compiler-only implementations outside the kernel: {skipped}."
