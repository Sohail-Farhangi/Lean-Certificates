module
public import Revision.YQDown

/-! Adjunction, uniqueness, and multiplication by a factor function for bounded transfer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
omit [IsProbabilityMeasure ν] in
theorem into_image (y : B ν) : B.pull hf y ∈ (space hf).S :=
  entry (image hf) ⟨y,rfl⟩

theorem pair (x : B μ) (y : B ν) :
    (B.state ν).m (down hf x * y) = (B.state μ).m (x * B.pull hf y) := by
  rw [← B.pull_int hf,map_mul,down_spec,← (space hf).tested _ _ (into_image hf y)]

theorem down_mul (x : B μ) (y : B ν) :
    down hf (B.pull hf y * x) = y * down hf x := by
  apply pull_inj hf
  rw [down_spec,(space hf).pull _ (into_image hf y),map_mul,down_spec]

theorem down_pull (y : B ν) : down hf (B.pull hf y) = y := by
  apply pull_inj hf
  rw [down_spec,(space hf).fix _ (into_image hf y)]

omit [IsProbabilityMeasure μ] in
theorem unique {x y : B ν} (h : ∀ z, (B.state ν).m (x*z) = (B.state ν).m (y*z)) :
    x = y := by
  apply sub_eq_zero.mp
  apply (B.state ν).separate
  rw [sub_mul,map_sub,h,sub_self]

end Katznelson.Lifting.Fibres
end
