module
public import Revision.YQRange

/-! Bounded transfer along an arbitrary probability-preserving factor map. -/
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
theorem pull_inj : Injective (B.pull hf) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (B.state ν).separate
  rw [← B.pull_int hf,map_mul,map_sub,h,sub_self,zero_mul,map_zero]

abbrev image := (B.pull hf).range
abbrev space := basis (image hf)

theorem has_down (x : B μ) : ∃ y, B.pull hf y = (space hf).e x :=
  descends hf ((space hf).mem x)

def down : B μ →ₗ[ℝ] B ν where
  toFun x := (has_down hf x).choose
  map_add' x y := by
    apply pull_inj hf
    rw [(has_down _ _).choose_spec,map_add,map_add,(has_down _ _).choose_spec,
      (has_down _ _).choose_spec]
  map_smul' r x := by
    apply pull_inj hf
    rw [(has_down _ _).choose_spec,map_smul,RingHom.id_apply,map_smul,
      (has_down _ _).choose_spec]

theorem down_spec (x : B μ) : B.pull hf (down hf x) = (space hf).e x :=
  (has_down hf x).choose_spec

end Katznelson.Lifting.Fibres
end
