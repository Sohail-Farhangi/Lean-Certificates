module
public import Katznelson.Stage
public import Mathlib.Analysis.Convex.PartitionOfUnity

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Filter Topology

open scoped Quaternion
variable {X Y : Type} [MetricSpace Y] [CompactSpace Y] {κ η : ℝ}

theorem smooth_cover (π : X → Y) (hp : Function.Surjective π)
    (g : X → Spin) (hk : κ < 1) (he : 0 < η)
    (h : ∀ x y, dist (π x) (π y) ≤ η → dist (g x) (g y) ≤ κ) :
    ∃ f : Y → Spin, Continuous f ∧ ∀ x, dist (f (π x)) (g x) ≤ 2*κ := by
  let C (y : Y) := ⋂ x : X, ⋂ _ : π x = y, Metric.closedBall (g x).val κ
  have hC (y : Y) : Convex ℝ (C y) :=
    convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _
  have hloc (y : Y) : ∃ q, ∀ᶠ z in 𝓝 y, q ∈ C z := by
    obtain ⟨x,rfl⟩ := hp y
    refine ⟨(g x).val,Metric.eventually_nhds_iff_ball.mpr ⟨η,he,fun z hz => ?_⟩⟩
    apply Set.mem_iInter.mpr
    intro w
    apply Set.mem_iInter.mpr
    rintro rfl
    exact h x w (by rw [dist_comm]; exact (Metric.mem_ball.mp hz).le)
  obtain ⟨u,hu⟩ := exists_continuous_forall_mem_convex_of_local_const hC hloc
  have near (x : X) : dist (u (π x)) (g x).val ≤ κ :=
    Metric.mem_closedBall.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hu (π x)) x) rfl)
  have hn (x : X) : |‖u (π x)‖ - 1| ≤ κ := by
    have h₁ := near x
    rw [dist_eq_norm] at h₁
    simpa using (abs_norm_sub_norm_le _ _).trans h₁
  have hp' (y : Y) : 0 < ‖u y‖ := by
    obtain ⟨x,rfl⟩ := hp y
    linarith [(abs_le.mp (hn x)).1]
  let f (y : Y) : Spin := ⟨‖u y‖⁻¹ • u y,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (hp' y).le,
      inv_mul_cancel₀ (hp' y).ne']⟩
  refine ⟨f,Continuous.subtype_mk
    ((u.continuous.norm.inv₀ fun y => (hp' y).ne').smul u.continuous) _,fun x => ?_⟩
  have hd : dist (f (π x)).val (u (π x)) ≤ κ := by
    have hfu (y : Y) : ‖u y‖ • (f y).val = u y := smul_inv_smul₀ (hp' y).ne' _
    rw [dist_comm,dist_eq_norm,← hfu (π x)]
    rw [show ‖u (π x)‖ • (f (π x)).val - (f (π x)).val =
        (‖u (π x)‖ - 1) • (f (π x)).val by rw [sub_smul,one_smul],norm_smul,Spin.norm,mul_one,Real.norm_eq_abs]
    exact hn x
  exact (dist_triangle _ (u (π x)) _).trans ((add_le_add hd (near x)).trans (by linarith))

end Katznelson.FiniteRotation
end
