module

import all Sharp.Statements
import all Sharp.Cube
import all Sharp.Walsh
import all Sharp.Sphere
import all Sharp.Scalar
import all Sharp.Pair
import all Sharp.Noise
import all Sharp.Spectrum
import all Sharp.Edges
import all Sharp.Middle
import all Sharp.Estimates
import all Sharp.LogError
import all Sharp.Comparison
import all Sharp.Density
import all Sharp.Recurrence
import all Sharp.Incidence
import all Sharp.Block
import all Sharp.Tensor
import all Sharp.Limit
import all Sharp.Catalogue
import all Sharp.ReturnBlocks
import all Sharp.Orbit
import all Sharp.FiniteLaw
import all Sharp.Extension
import all Sharp.Joint
import all Sharp.Stationary
import all Sharp.NormalSum
import all Sharp.Tail
import all Sharp.GaussianEvents
import all Sharp.TimeChange
import all Sharp.Obstruction
import all Sharp.Parameters
import all Sharp.Circle
import all Sharp.Kernel
import all Sharp.Gram
import all Sharp.Phases
import all Sharp.Optimal
import all Sharp.Moduli
import all Sharp.Trig
import all Sharp.Factor
import all Sharp.Cosine
import all Sharp.Local
import all Sharp.Weak
import all Sharp.Digits
import all Sharp.Product
import all Sharp.Weighted
import all Sharp.Riesz
import all Sharp.Mixture
import all Sharp.Nested
import all Sharp.Wrap
import all Sharp.AnyScales
import all Sharp.BlockStatements
import all Sharp.Limsup
import all Sharp.Consequences
import all Sharp.BooleanBlocks
import all Sharp.BooleanLaw
import all Sharp.WalshMixture
import all Sharp.BooleanDual
import all Sharp.BooleanProduct
import all Sharp.BooleanSkew
import all Sharp.Observable
import all Sharp.SpinObservable
import all Sharp.GroupWitness
import all Sharp.BooleanMain
import all Sharp.BooleanAtom
import all Sharp.CharacterSpace
import all Sharp.BooleanGaussian
import all Sharp.Bridges
import all Sharp.MainTargets
import all Sharp.CubeTargets
import all Sharp.BlockTargets
import all Sharp.FourierTargets
import all Sharp.GaussianTargets
import all Sharp.UnitNorm
import all Sharp.BooleanTargets
import all Sharp.Questions
import all Sharp.IPSums
import all Sharp.IPTrimming
import all Sharp.SignedTimes
import all Sharp.QuestionTargets
import all Sharp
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
        if (`Sharp).isPrefixOf modName || modName == `Palomar.Solution then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."
