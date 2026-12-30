import Lean
import Lean.Replay

/-!
Replay the project against a kernel environment containing only the external
imports. The source module list is fixed so no other local files, in
particular the separate Palomar challenge, can enter the replay.
-/

open Lean

def proofModules : Array Name := #[
  `Sharp.Statements,
  `Sharp.Cube,
  `Sharp.Walsh,
  `Sharp.Sphere,
  `Sharp.Scalar,
  `Sharp.Pair,
  `Sharp.Noise,
  `Sharp.Spectrum,
  `Sharp.Edges,
  `Sharp.Middle,
  `Sharp.Estimates,
  `Sharp.LogError,
  `Sharp.Comparison,
  `Sharp.Density,
  `Sharp.Recurrence,
  `Sharp.Incidence,
  `Sharp.Block,
  `Sharp.Tensor,
  `Sharp.Limit,
  `Sharp.Catalogue,
  `Sharp.ReturnBlocks,
  `Sharp.Orbit,
  `Sharp.FiniteLaw,
  `Sharp.Extension,
  `Sharp.Joint,
  `Sharp.Stationary,
  `Sharp.NormalSum,
  `Sharp.Tail,
  `Sharp.GaussianEvents,
  `Sharp.TimeChange,
  `Sharp.Obstruction,
  `Sharp.Parameters,
  `Sharp.Circle,
  `Sharp.Kernel,
  `Sharp.Gram,
  `Sharp.Phases,
  `Sharp.Optimal,
  `Sharp.Moduli,
  `Sharp.Trig,
  `Sharp.Factor,
  `Sharp.Cosine,
  `Sharp.Local,
  `Sharp.Weak,
  `Sharp.Digits,
  `Sharp.Product,
  `Sharp.Weighted,
  `Sharp.Riesz,
  `Sharp.Mixture,
  `Sharp.Nested,
  `Sharp.Wrap,
  `Sharp.AnyScales,
  `Sharp.BlockStatements,
  `Sharp.Limsup,
  `Sharp.Consequences,
  `Sharp.BooleanBlocks,
  `Sharp.BooleanLaw,
  `Sharp.WalshMixture,
  `Sharp.BooleanDual,
  `Sharp.BooleanProduct,
  `Sharp.BooleanSkew,
  `Sharp.Observable,
  `Sharp.SpinObservable,
  `Sharp.GroupWitness,
  `Sharp.BooleanMain,
  `Sharp.BooleanAtom,
  `Sharp.CharacterSpace,
  `Sharp.BooleanGaussian,
  `Sharp.Bridges,
  `Sharp.MainTargets,
  `Sharp.CubeTargets,
  `Sharp.BlockTargets,
  `Sharp.FourierTargets,
  `Sharp.GaussianTargets,
  `Sharp.UnitNorm,
  `Sharp.BooleanTargets,
  `Sharp.Questions,
  `Sharp.IPSums,
  `Sharp.IPTrimming,
  `Sharp.SignedTimes,
  `Sharp.QuestionTargets,
  `Sharp,
  `Palomar.Solution
]

def dependencies : Array Import := #[
  {module := `Mathlib.Algebra.BigOperators.Field},
  {module := `Mathlib.Algebra.BigOperators.Fin},
  {module := `Mathlib.Algebra.BigOperators.Group.Finset.Basic},
  {module := `Mathlib.Algebra.BigOperators.Ring.Finset},
  {module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
  {module := `Mathlib.Algebra.Polynomial.Coeff},
  {module := `Mathlib.Algebra.Polynomial.Derivative},
  {module := `Mathlib.Algebra.Polynomial.Eval.Defs},
  {module := `Mathlib.Algebra.Polynomial.Roots},
  {module := `Mathlib.Analysis.Calculus.Deriv.MeanValue},
  {module := `Mathlib.Analysis.Convex.Integral},
  {module := `Mathlib.Analysis.Convex.SpecificFunctions.Basic},
  {module := `Mathlib.Analysis.Fourier.AddCircle},
  {module := `Mathlib.Analysis.SpecialFunctions.Log.Deriv},
  {module := `Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics},
  {module := `Mathlib.Analysis.SpecialFunctions.Pow.Deriv},
  {module := `Mathlib.Analysis.SpecialFunctions.Pow.Real},
  {module := `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds},
  {module := `Mathlib.Analysis.SpecificLimits.Basic},
  {module := `Mathlib.Data.Fin.Tuple.Sort},
  {module := `Mathlib.Data.Finset.SymmDiff},
  {module := `Mathlib.Data.Finsupp.Basic},
  {module := `Mathlib.Data.Finsupp.Encodable},
  {module := `Mathlib.Data.Fintype.Powerset},
  {module := `Mathlib.Data.Int.ModEq},
  {module := `Mathlib.Data.Nat.ChineseRemainder},
  {module := `Mathlib.Data.Nat.Dist},
  {module := `Mathlib.Data.Nat.Pairing},
  {module := `Mathlib.Data.Nat.Prime.Infinite},
  {module := `Mathlib.Data.ZMod.Basic},
  {module := `Mathlib.Dynamics.Ergodic.MeasurePreserving},
  {module := `Mathlib.LinearAlgebra.Matrix.PosDef},
  {module := `Mathlib.Logic.Equiv.Fin.Basic},
  {module := `Mathlib.MeasureTheory.Constructions.Polish.Basic},
  {module := `Mathlib.MeasureTheory.Constructions.Projective},
  {module := `Mathlib.MeasureTheory.Function.LpSpace.Basic},
  {module := `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap},
  {module := `Mathlib.MeasureTheory.Integral.Bochner.SumMeasure},
  {module := `Mathlib.MeasureTheory.Integral.Prod},
  {module := `Mathlib.MeasureTheory.Measure.Dirac.Basic},
  {module := `Mathlib.MeasureTheory.Measure.ProbabilityMeasure},
  {module := `Mathlib.MeasureTheory.Measure.Prod},
  {module := `Mathlib.MeasureTheory.Measure.Prokhorov},
  {module := `Mathlib.MeasureTheory.Measure.Real},
  {module := `Mathlib.MeasureTheory.Measure.WithDensity},
  {module := `Mathlib.Order.Interval.Finset.Fin},
  {module := `Mathlib.Order.LiminfLimsup},
  {module := `Mathlib.Probability.Distributions.Gaussian.Fernique},
  {module := `Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic},
  {module := `Mathlib.Probability.Distributions.Gaussian.Multivariate},
  {module := `Mathlib.Probability.Distributions.Gaussian.Real},
  {module := `Mathlib.Probability.ProductMeasure},
  {module := `Mathlib.Tactic.FieldSimp},
  {module := `Mathlib.Tactic.FinCases},
  {module := `Mathlib.Tactic.Linarith}
]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let ext ← importModules dependencies {}
  let sol ← importModules #[{module := `Palomar.Solution}] {}
  let mut used : NameSet := {}
  let mut added : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in sol.constants.toList do
    if let some idx := sol.getModuleIdxFor? n then
      if let some owner := sol.allImportedModuleNames[idx.toNat]? then
        if proofModules.contains owner then
          used := used.insert owner
          if ext.contains n then
            throw <| IO.userError s!"Unexpected duplicate in the external imports {n}"
          added := added.insert n ci
  for m in proofModules do
    if !(sol.allImportedModuleNames.contains m) then throw <| IO.userError s!"Missing module {m}"
    if m != `Sharp && !(used.contains m) then throw <| IO.userError s!"No declarations in {m}"
  IO.println s!"Replaying {added.size} declarations from {proofModules.size} modules."
  discard <| ext.toKernelEnv.replay added
  IO.println "Kernel replay passed."
