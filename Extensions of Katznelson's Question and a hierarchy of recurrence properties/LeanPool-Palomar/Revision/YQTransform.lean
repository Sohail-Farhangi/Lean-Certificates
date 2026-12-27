module
public import Revision.YQShear
public import Revision.YQEvaluate

/-! The two matrix identities before passage to a factor of the skew product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
open HaarFrames Reduction
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {Z Y : Process} (a : Raw Z K) (p : Packet K)
theorem shifted_ae (n : ℤ) (i : p.I) :
    (B.pull (step_mp a ν n) (coord p ν Z i)).rep =ᵐ[Z.μ.prod ν] fun z =>
      p.u i (a.c n z.1 * z.2) :=
  (B.pull_ae _ _).trans ((coord_ae _ _ _).comp_tendsto
    (step_mp a ν n).quasiMeasurePreserving.tendsto_ae)

omit [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
theorem matrix_ae (n : ℤ) (i j : p.I) :
    (fst Z.μ ν (entry a p n i j)).rep =ᵐ[Z.μ.prod ν] fun z =>
      p.a i j (a.c n z.1) :=
  (B.pull_ae measurePreserving_fst _).trans ((entry_ae a p n i j).comp_tendsto
    measurePreserving_fst.quasiMeasurePreserving.tendsto_ae)

theorem forward (n : ℤ) (i : p.I) :
    B.pull (step_mp a ν n) (coord p ν Z i) =
      ∑ j, fst Z.μ ν (entry a p n i j) * coord p ν Z j := by
  apply B.ext
  refine (shifted_ae a p n i).trans (EventuallyEq.trans ?_
    (eval_dot (matrix_ae a p n i) (coord_ae p Z)).symm)
  exact Eventually.of_forall fun z => p.translate i _ _

theorem backward (n : ℤ) (i : p.I) :
    coord p ν Z i =
      ∑ j, fst Z.μ ν (entry a p n j i) * B.pull (step_mp a ν n) (coord p ν Z j) := by
  apply B.ext
  refine (coord_ae p Z i).trans (EventuallyEq.trans ?_
    (eval_dot (fun j => matrix_ae a p n j i) (shifted_ae a p n)).symm)
  exact Eventually.of_forall fun z => p.reverse i _ _

end Katznelson.Lifting.Fibres
end
