module

import all NilBohr.WeightedMatrices
import all NilBohr.FiniteDifferences
import all NilBohr.PolynomialRounding
import all NilBohr.CanonicalRepresentative
import all NilBohr.CanonicalRepresentatives
import all NilBohr.SizeFunction
import all NilBohr.Interpolation
import all NilBohr.CoefficientCompactness
import all NilBohr.PolynomialOscillation
import all NilBohr.MatrixPolynomialOscillation
import all NilBohr.UniformSampling
import all NilBohr.FirstExit
import all NilBohr.NormalizedColoring
import all NilBohr.ActualSizeColoring
import all NilBohr.FiniteVanDerWaerden
import all NilBohr.BoxProgression
import all NilBohr.BoundedStepRounding
import all NilBohr.LeadingCoefficientControl
import all NilBohr.UniformMatrixApproximation
import all NilBohr.Definitions
import all NilBohr.MatrixOrbitColoring
import all NilBohr.LastColumn
import all NilBohr.MatrixDecoding
import all NilBohr.SpecialGPEncoding
import all NilBohr.PrincipalIntervals
import all NilBohr.FamilyEncoding
import all NilBohr.WeightCongruence
import all NilBohr.DecodingBridge
import all NilBohr.Consequences
import all NilBohr.MainTheorem
import all NilBohr.Theorems
import all NilBohr.GeneralDensity
import all NilBohr.SequenceDensity
import all NilBohr.BanachDensity
import all NilBohr.BohrConsequences
import all NilBohr.BohrNumericalBound
import all NilBohr.BoxColoring
import all NilBohr.CanonicalRepInvariance
import all NilBohr.DensityCounterexample
import all NilBohr.ExactSizeLemmas
import all NilBohr.ExampleThree
import all NilBohr.FactorialClearing
import all NilBohr.FurtherQuestions
import all NilBohr.FiniteColorDensity
import all NilBohr.MultiplicativeDensity
import all NilBohr.NeighborhoodConsequences
import all NilBohr.PaperDefinitions
import all NilBohr.QuantitativeBohrEnergy
import all NilBohr.QuantitativeBohrShell
import all NilBohr.QuantitativeBohrPigeonhole
import all NilBohr.QuantitativeBohrColoring
import all NilBohr.RichterDensity
import all NilBohr.SharpMatrixApproximation
import all NilBohr.TopologicalReturnTimes
import all NilBohr.WeightedInverse
import all NilBohr.ClopenDefinitions
import all NilBohr.Piecewise
import all NilBohr.SyndeticReturns
import all NilBohr.ProLimits
import all NilBohr.LinearVisits
import all NilBohr.Semiopen
import all NilBohr.ClopenCorrespondence
import all NilBohr.SimultaneousReturns
import all NilBohr.ThreeColors
import all NilBohr.FactorArgument
import all NilBohr.Alweiss
import all NilBohr.Odd
import all NilBohr.NilSystems
import all NilBohr.Separation
import all NilBohr.AlweissPrefix
import all NilBohr.AlweissJoining
import all NilBohr.ArithmeticFilter
import all NilBohr.TriangularReturns
import all NilBohr.NilCoordinates
import all NilBohr.ReverseModels
import all NilBohr.AlweissCompact
import all NilBohr.BoundedDecoder
import all NilBohr.AlweissGraph
import all NilBohr.AlweissFrequencies
import all NilBohr.AlweissOrbit
import all NilBohr.AlweissSeparation
import all NilBohr.AlweissAnnihilator
import all NilBohr.AlweissTowerDefs
import all NilBohr.AlweissTowerMinimal
import all NilBohr.AlweissVertical
import all NilBohr.AlweissSpectrumDefs
import all NilBohr.AlweissSpectrumBase
import all NilBohr.AlweissRank
import all NilBohr.AlweissRow
import all NilBohr.AlweissSpectrum
import all NilBohr.AlweissTowers
import all NilBohr.PolynomialReduction
import all NilBohr.PolynomialGroup
import all NilBohr.CircleKernel
import all NilBohr.NewtonCharacters
import all NilBohr.NewtonLifts
import all NilBohr.NewtonTower
import all NilBohr.AlweissWeightedCircleTower
import all NilBohr.DiagonalSaturation
import all NilBohr.FiberRecurrence
import all NilBohr.MinimalPoints
import all NilBohr.FiberLifting
import all NilBohr.CubePairs
import all NilBohr.JointFactor
import all NilBohr.MaximalFactor
import all NilBohr.Routes
import all NilBohr.PairCriterion
import all NilBohr.PolynomialModels
import all NilBohr.FacePairs
import all NilBohr.FaceIdeal
import all NilBohr.FaceActions
import all NilBohr.FaceLayers
import all NilBohr.RegionalPairs
import all NilBohr.PaperMatrix
import all NilBohr.V4
import all NilBohr.SizeSequences
import all NilBohr.ArithmeticOrbits
import all NilBohr.Construction
import all NilBohr.PolySeparation
import all NilBohr.FaceRelation
import all NilBohr.FaceQuotient
import all NilBohr.CompactQuotient
import all NilBohr.FiniteOrder
import all NilBohr.PolyFiniteOrder
import all NilBohr.MetricPairs
import all NilBohr.ProductSize
import all NilBohr.ProductVariation
import all NilBohr.ProductSampling
import all NilBohr.PaperDilation
import all NilBohr.ProductRounding
import all NilBohr.ProductAlgebra
import all NilBohr.ProductSharp
import all NilBohr.Paper
import all NilBohr.PolyMaximal
import all NilBohr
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
        if (`NilBohr).isPrefixOf modName || modName == `Palomar.Solution then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."
