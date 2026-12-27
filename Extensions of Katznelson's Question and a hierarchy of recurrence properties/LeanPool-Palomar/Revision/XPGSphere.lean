module
public import Revision.XPGOrder

/-! Lemma 11.1 with values in the actual Euclidean unit sphere and a strict supremum bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev TwoSphere := Metric.sphere (0 : Ambient) 1

theorem asSphere {x : Vec} (hx : UnitVec x) :
    (WithLp.toLp 2 x : Ambient) ∈ TwoSphere := by
  rw [TwoSphere,Metric.mem_sphere,dist_zero_right,EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  rw [show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 from hx,Real.sqrt_one]

theorem printed11_1 {η : ℝ} (he : 0 < η) :
    ∃ p : ℕ, ∃ _ : NeZero p, 2 ≤ p ∧ orderOf (pivot p) = p*(p+1) ∧
      (∀ g, pivot p * g = g * pivot p) ∧
      ∃ V : Twin p → TwoSphere, Continuous V ∧
        (⨆ g, ‖(V (pivot p * g)).val + (V g).val‖) < η := by
  obtain ⟨p,hp,h₂,_,hc,V,hV,hu,h⟩ := lemma11_1 he
  let W : Twin p → TwoSphere := fun g => ⟨WithLp.toLp 2 (V g),asSphere (hu g)⟩
  refine ⟨p,hp,h₂,pivot_order p,hc,W,
    ((PiLp.continuous_toLp 2 _).comp hV).subtype_mk _,?_⟩
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ciSup_le
  intro g
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [PiLp.add_apply,Real.norm_eq_abs,sq_abs,W,WithLp.ofLp_toLp] using h g


end Katznelson.CentralShift
end
