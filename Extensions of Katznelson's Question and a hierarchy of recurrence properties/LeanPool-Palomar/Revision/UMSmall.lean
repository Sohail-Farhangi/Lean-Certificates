module
public import Revision.UMDirection
public import Revision.ULLayer

/-! Lifting from a compact quotient into an arbitrary prescribed neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
open MeasureTheory
variable {E K : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [TopologicalSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem small_lift {D : Type} [Monoid D] [TopologicalSpace D] [T2Space D]
    (π : K →* D) (hp : Continuous π) {U : Set K} (hu : U ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 1, y ∈ Set.range π → ∃ x ∈ U, π x = y := by
  obtain ⟨V,hv,ho,he⟩ := mem_nhds_iff.mp hu
  let S := {x : K | ∀ z, π z = 1 → z*x ∉ V}
  have hc : IsClosed S := by
    unfold S
    refine Lifting.RegisterAction.Stability.isClosed_setOf_forall' fun z =>
      Lifting.RegisterAction.Stability.isClosed_setOf_forall' fun _ => ?_
    exact ho.isClosed_compl.preimage (continuous_const.mul continuous_id)
  have hn : (1:D) ∉ π '' S := by
    rintro ⟨x,hx,h⟩
    exact hx x⁻¹ (by have hd := map_mul π x⁻¹ x; rw [inv_mul_cancel,map_one,h,mul_one] at hd; exact hd.symm) (by simpa using he)
  filter_upwards [(hc.isCompact.image hp).isClosed.isOpen_compl.mem_nhds hn] with y hy
  rintro ⟨x,rfl⟩
  have hh : ¬ ∀ z, π z = 1 → z*x ∉ V := fun h => hy ⟨x,h,rfl⟩
  push Not at hh
  obtain ⟨z,hz,ht⟩ := hh
  exact ⟨_,hv ht,by rw [map_mul,hz,one_mul]⟩

omit [NormedAlgebra ℝ E] [CompleteSpace E] [IsTopologicalGroup K] in
def image (π : K →* E) (h : Continuous π) : MatrixSet E where
  S := Set.range π
  closed := (isCompact_range h).isClosed
  one := ⟨1,map_one π⟩
  mul := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,map_mul π x y⟩
  inv := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x⁻¹,rfl⟩,by rw [← map_mul,inv_mul_cancel,map_one]⟩


end Curves

end Katznelson.Expressions
end
