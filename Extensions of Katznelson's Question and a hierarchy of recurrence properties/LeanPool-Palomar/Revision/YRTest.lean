module
public import Revision.YRPeriodic

/-! Approximate the periodic projection by one genuinely periodic vector; it may have arbitrarily large period. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem test (J : Law Z) {f : Space Z}
    (h : ∀ g ∈ per Z, ∃ q : Poly, J.copy q g = J.copy 0 g ∧
      ⟪J.copy q f,J.copy 0 f⟫ = 0 ∧
      ∀ u ∈ (per Z)ᗮ, ⟪J.copy q u,J.copy 0 f⟫ = 0) : f ∈ (per Z)ᗮ := by
  let P := (per Z).topologicalClosure
  let _ : CompleteSpace P := (per Z).isClosed_topologicalClosure.completeSpace_coe
  let x := P.starProjection f
  have hp : f-x ∈ (per Z)ᗮ :=
    Submodule.orthogonal_le (per Z).le_topologicalClosure (P.sub_starProjection_mem_orthogonal f)
  have hx : x ∈ closure (per Z : Set (Space Z)) := P.starProjection_apply_mem f
  have hh : closure (per Z : Set (Space Z)) ⊆ {g | |⟪g,f⟫| ≤ ‖g-x‖ * ‖f‖} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
    intro g hg
    obtain ⟨q,he,ht,hu⟩ := h g hg
    have hz := hu _ hp
    rw [map_sub,inner_sub_left,ht,zero_sub,neg_eq_zero] at hz
    have hl := norm_inner_le_norm (𝕜:=ℝ) (J.copy q (g-x)) (J.copy 0 f)
    rw [(J.copy q).norm_map,(J.copy 0).norm_map,map_sub,inner_sub_left,hz,sub_zero,
      he,(J.copy 0).inner_map_map,Real.norm_eq_abs] at hl
    exact hl
  have he : |⟪x,f⟫| ≤ ‖x-x‖ * ‖f‖ := hh hx
  have h0 : ⟪x,f⟫ = 0 := abs_nonpos_iff.mp (by simpa using he)
  have ht : ⟪x,f-x⟫ = 0 := (Submodule.mem_orthogonal _ _).mp
    (P.sub_starProjection_mem_orthogonal f) x (P.starProjection_apply_mem f)
  rw [inner_sub_right,h0,zero_sub,neg_eq_zero,inner_self_eq_zero] at ht
  simpa only [ht,sub_zero] using hp


end Katznelson.Lifting.Averaging.RationalPart
end
