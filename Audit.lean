module

import all Mixing.FMZSystems
import all Mixing.FMZRepresentations
import all Mixing.FMZDisintegration
import all Mixing.FMZAveraging
import all Mixing.FMZGeneration
import all Mixing.FMZChacon
import all Mixing.FMZLimits
import all Mixing.FMZAdditional
import all LightMixing.SupportFactors
import all LightMixing.Packing
import all LightMixing.ReplacementJoining
import all LightMixing.ConditionalSampling
import all LightMixing.Disjointness
import all LightMixing.Contractions
import all LightMixing.GaussianLaws
import all LightMixing.MildExample
import all LightMixing.MixingUltrafilters
import all LightMixing.SupportDegreeBound
import all LightMixing.SignConjugates
import all LightMixing.Covers
import all LightMixing.TwoPointExtensions
import all LightMixing.NoFiniteExtension
import all LightMixing.BernoulliProducts
import all LightMixing.SharpExamples
import all LightMixing.Cocycles
import all LightMixing.ProperFactor
import all LightMixing.ThreeIntervals
import all LightMixing.IntervalConstruction
import all LightMixing.LebesgueComponent
import all LightMixing.GeneralizedChacon
import all LightMixing.FiveIntervals
import all LightMixing.ExchangeDisjointness
import all LightMixing.ErgodicComponents
import all LightMixing.Suspensions
import all LightMixing.LinearRoof
import all LightMixing.KeaneParameters
import all LightMixing.SpecialFlows
import all LightMixing.FlowExamples
import all LightMixing.GroupSupport
import all LightMixing.AffineAction
import all LightMixing.StrictInclusions
import all LightMixing.DegreeSupplements
import all LightMixing.FurtherExchanges
import all LightMixing.TimeOne
import all LightMixing.FurtherFlows
import all LightMixing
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
        if (`LightMixing).isPrefixOf modName || (`Mixing).isPrefixOf modName || modName == `Palomar.Solution then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."
