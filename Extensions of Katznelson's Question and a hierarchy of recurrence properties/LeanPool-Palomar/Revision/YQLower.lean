module
public import Revision.YQShear
public import Revision.YQEquiv

/-! The transfer of a multiplier pulled from the common base. -/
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
variable {Z Y : Process} {a : Raw Z K} (c : RawCover a ν Y) (q : Levels.Factor Y Z)
    (hc : ∀ᵐ z ∂Z.μ.prod ν, q.π (c.π z) = z.1)

include hc in
omit [MetricSpace K] [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
theorem base_eq (y : B Z.μ) :
    B.pull c.mp (B.pull q.mp y) = fst Z.μ ν y := by
  rw [B.pull_comp]
  apply B.ext
  refine (B.pull_ae _ _).trans (EventuallyEq.trans ?_
    (B.pull_ae measurePreserving_fst _).symm)
  exact hc.mono fun _ hz => congrArg y.rep hz

include hc in
omit [MetricSpace K] [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K] [ν.IsMulLeftInvariant] in
theorem lower (y : B Z.μ) (x : B (Z.μ.prod ν)) :
    down c.mp (fst Z.μ ν y * x) = B.pull q.mp y * down c.mp x := by
  rw [← base_eq c q hc,down_mul]

theorem eq_down (n : ℤ) (x : B (Z.μ.prod ν)) :
    down c.mp (B.pull (step_mp a ν n) x) = B.pull (Y.mp n) (down c.mp x) :=
  down_equivariant c.mp (step_mp a ν n) (Y.mp n) (c.intertwine n) (onto Y n) _

end Katznelson.Lifting.Fibres
end
