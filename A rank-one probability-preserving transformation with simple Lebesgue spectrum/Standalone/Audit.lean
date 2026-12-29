module

import all RankOne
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
  unless modules.toList.length == 1 && checked > 0 && priv > 0 do
    throwError "Unexpected audit scope. Found {modules.toList.length} modules."
  logInfo m!"Proof modules checked = {modules.toList.length}"
  logInfo m!"Checked {checked} declarations, including {priv} private names. Permitted axioms only."

#print axioms RankOne.finite
#print axioms RankOne.Recipe.realize
#print axioms RankOne.Recipe.Realization.equivalence
#print axioms RankOne.model_iff_orbit
#print axioms RankOne.theorem_1_1
#print axioms RankOne.Submission.theorem_1_1
