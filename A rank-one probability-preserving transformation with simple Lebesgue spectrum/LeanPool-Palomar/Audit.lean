module

import all OAI.Analysis.Littlewood.ProductProbability
import all OAI.Analysis.Littlewood.Nibble
import all OAI.Analysis.Littlewood.Matching
import all OAI.Analysis.Littlewood.Averages
import all OAI.Analysis.Littlewood.FiniteRank
import all OAI.Analysis.Littlewood.Chunks
import all OAI.Analysis.Littlewood.DependentMoments
import all OAI.Analysis.Littlewood.SlotGraph
import all OAI.Analysis.Littlewood.SlotParameters
import all OAI.Analysis.Littlewood.IntervalPacking
import all OAI.Analysis.Littlewood.BinaryPacket
import all OAI.Analysis.Littlewood.Curvature
import all OAI.Analysis.Littlewood.Cutoff
import all OAI.Analysis.Littlewood.Gaussian
import all OAI.Analysis.Littlewood.QuadraticTail
import all OAI.Analysis.Littlewood.Spreading
import all OAI.Analysis.Littlewood.SamplingTail
import all OAI.Analysis.Littlewood.SamplingEnergy
import all OAI.Analysis.Littlewood.ModeSampling
import all OAI.Analysis.Littlewood.BlockSampling
import all RankOne.Data
import all RankOne.Trial
import all RankOne.Labels
import all RankOne.Round
import all RankOne.Modulate
import all RankOne.Spread
import all RankOne.Modes
import all RankOne.Sample
import all RankOne.Finite
import all RankOne.Band
import all RankOne.Recipe
import all RankOne.Weighted
import all RankOne.Change
import all RankOne.Haar
import all RankOne.Target
import all RankOne.Cyclic
import all RankOne.Dense
import all RankOne.Space
import all RankOne.Periodic
import all RankOne.Average
import all RankOne.Limit
import all RankOne.Tower
import all RankOne.Windows
import all RankOne.Rank
import all RankOne.Indicators
import all RankOne.Koopman
import all RankOne.Bases
import all RankOne.Total
import all RankOne.Ergodicity
import all RankOne.Link
import all RankOne.Gram
import all RankOne.Extension
import all RankOne.Equivalence
import all RankOne.UnitCircle
import all RankOne.Orbit
import all RankOne
import all Palomar.Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check every declaration owned by the proof modules, including private
auxiliaries. The separately compiled challenge must be absent. -/
run_cmd do
  let env := (← getEnv).setExporting false
  if env.allImportedModuleNames.contains `Palomar.Challenge then
    throwError "The statement-only challenge entered the proof library."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut priv : Nat := 0
  let mut modules : NameSet := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if let some m := env.allImportedModuleNames[idx.toNat]? then
        if (`RankOne).isPrefixOf m || (`OAI).isPrefixOf m || m == `Palomar.Solution then
          modules := modules.insert m
          if let .axiomInfo _ := ci then
            throwError "Project axiom {n}"
          let unexpected := (← collectAxioms n).filter fun ax ↦ !allowed.contains ax
          unless unexpected.isEmpty do
            throwError "Unexpected axiom dependencies of {n}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName n then priv := priv + 1
  for n in [`RankOne.finite, `RankOne.Recipe.realize,
      `RankOne.Recipe.Realization.rank_one, `RankOne.Recipe.Realization.ergodic,
      `RankOne.Recipe.Realization.equivalence, `RankOne.model_iff_orbit, `RankOne.theorem_1_1,
      `RankOne.Submission.theorem_1_1] do
    unless env.contains n do throwError "Missing target {n}"
  unless modules.toList.length == 57 && checked > 0 && priv > 0 do
    throwError "Unexpected audit scope. Found {modules.toList.length} modules."
  logInfo m!"Proof modules checked = {modules.toList.length}"
  logInfo m!"Checked {checked} declarations, including {priv} private names. Permitted axioms only."

#print axioms RankOne.finite
#print axioms RankOne.Recipe.realize
#print axioms RankOne.Recipe.Realization.equivalence
#print axioms RankOne.model_iff_orbit
#print axioms RankOne.theorem_1_1
#print axioms RankOne.Submission.theorem_1_1
