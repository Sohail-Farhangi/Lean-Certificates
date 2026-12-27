module
public import Revision.ZMExpect

/-! Existence of conditional expectations on the concrete algebra, with the dual density property. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] (A : Subalgebra ℝ (B μ))
theorem take_total (x : B μ) : (B.state μ).m (take A x) = (B.state μ).m x := by
  have he := (room A).starProjection_inner_eq_zero x.vec _ (entry A A.one_mem)
  rw [inner_sub_left,← take_vec A,B.inner,B.inner,mul_one,mul_one,sub_eq_zero] at he
  exact he.symm

def basis : Base (B.state μ) where
  S := full A
  e := expect A
  mem := by
    intro x
    change (take A x).vec ∈ room A
    rw [take_vec]
    exact (room A).starProjection_apply_mem _
  fix := by
    intro x hx
    apply B.injective
    change (take A x).vec = x.vec
    rw [take_vec]
    exact Submodule.starProjection_eq_self_iff.mpr hx
  pull := take_mult A
  total := take_total A

theorem hasBases (μ : Measure Ω) [IsProbabilityMeasure μ] : HasBases (B.state μ) :=
  fun A => ⟨basis A,full_le A,fun _ hx => full_test A hx⟩
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
