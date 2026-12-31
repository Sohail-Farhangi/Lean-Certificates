module

import all PartialMixing
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let whitelist : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut priv : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some m := env.allImportedModuleNames[idx.toNat]? then
        if m == `PartialMixing then
          let extra := (← collectAxioms name).filter fun ax ↦ !whitelist.contains ax
          unless extra.isEmpty do throwError "Unexpected axioms of {name}: {extra}"
          checked := checked + 1
          if Lean.isPrivateName name then priv := priv + 1
  unless checked > 0 && priv > 0 do throwError "No declarations imported"
  logInfo m!"Checked {checked} local declarations including {priv} private names."

#print axioms PMix.theoremA
#print axioms PMix.Lebesgue.theoremA_completed
#print axioms PMix.Fixed.theoremB
#print axioms PMix.Fixed.equalityB
#print axioms PMix.Lebesgue.theoremB_completed
#print axioms PMix.Lebesgue.theoremB_pressure_completed
#print axioms PMix.Fixed.theoremC
#print axioms PMix.Lebesgue.theoremC_completed
#print axioms PMix.Fixed.Prism.explicitConstant
#print axioms PMix.Submission.theoremA
#print axioms PMix.Submission.theoremB
#print axioms PMix.Submission.theoremC
