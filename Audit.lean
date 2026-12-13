module

import all Szemeredi.Symbols
import all Szemeredi.Systems
import all Szemeredi.Rank
import all Szemeredi.Blocks
import all Szemeredi.Bridge
import all Szemeredi.Hull
import all Szemeredi.Maximize
import all Szemeredi.Correspondence
import all Szemeredi.MixedDefs
import all Szemeredi.Orbit
import all Szemeredi.Common
import all Szemeredi.Mixed
import all Szemeredi.WalkMean
import all Szemeredi.Energy
import all Szemeredi.WalkBound
import all Szemeredi.WalkCorrelation
import all Szemeredi.Law
import all Szemeredi.Idempotents
import all Szemeredi.Corners
import all Szemeredi.Actions
import all Szemeredi.Results
import all Szemeredi.Threshold
import all Szemeredi.Density
import all Szemeredi.Strict
import all Szemeredi.Amenable
import all Szemeredi.NullCover
import all Szemeredi.Pullback
import all Szemeredi.Envelope
import all Szemeredi.Stationary
import all Szemeredi.Admissible
import all Szemeredi.SeedBox
import all Szemeredi.Support
import all Szemeredi.SeedModel
import all Szemeredi.WAP
import all Szemeredi.Annuli
import all Szemeredi.Backward
import all Szemeredi.Prediction
import all Szemeredi.Simplex
import all Szemeredi.Recoverable
import all Szemeredi.Coin
import all Szemeredi.Forbidden
import all Szemeredi.QuotientExample
import all Szemeredi.Tree
import all Szemeredi.TreeLaw
import all Szemeredi.SmallPrediction
import all Szemeredi.Punctured
import all Szemeredi.Quantize
import all Szemeredi.GridCode
import all Szemeredi.Trace
import all Szemeredi.Cube
import all Szemeredi.Dense
import all Szemeredi.Range
import all Szemeredi.TreeMin
import all Szemeredi.TreeVariance
import all Szemeredi.TreeCounts
import all Szemeredi
import all Palomar.Solution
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
        if (`Szemeredi).isPrefixOf modName || modName == `Palomar.Solution then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."
