module

import all IET
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check the transitive kernel dependencies of the project declarations,
including private declarations exported through proof bodies. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut privateChecked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some modName := env.allImportedModuleNames[idx.toNat]? then
        if modName == `IET then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."


#print axioms IET.statementA_iff_ordinary
#print axioms IET.commensurable
#print axioms IET.statementA_iff_noLive
#print axioms IET.Chart.minimal
#print axioms IET.Chart.Induction.realized
#print axioms IET.Chart.Minimal.no_tie
#print axioms IET.Chart.Step.counts
#print axioms IET.Boundary.matrix_boundary_of_returns
#print axioms IET.Chart.ergodic_paths
#print axioms IET.Chart.Moves.slide
#print axioms IET.Tests.gram_iff
#print axioms IET.Extraction.Line.extract
#print axioms IET.Tests.select_trace
#print axioms IET.Chart.Dynamics.Mark.Pairing.line
#print axioms IET.Split.section_rule
#print axioms IET.Extraction.clock_obstruction
#print axioms IET.statementA_of_noExpansion
#print axioms IET.theoremA
#print axioms IET.solve
#print axioms IET.solve_partition
