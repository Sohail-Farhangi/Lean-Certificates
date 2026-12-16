module
public import Katznelson.TorusRotation

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Metric

variable {N : ℕ}

theorem grid_approx (θ : Fin N → Torus) (U : Set (Fin N → Torus)) (hop : IsOpen U)
    (hθ : θ ∈ U) {T : ℕ} (hT : 0 < T) (B : ℕ) :
    ∃ Q : ℕ, B < Q ∧ T ∣ Q ∧ ∃ a ∈ U, (Q:ℤ) • a = 0 := by
  obtain ⟨ρ,hρ,hu⟩ := Metric.isOpen_iff.mp hop _ hθ
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ρ)
  let Q := T*(L+B+1)
  have hq : L+B+1 ≤ Q := Nat.le_mul_of_pos_left _ hT
  have hp : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hv : 1 / (Q:ℝ) < ρ := by
    rw [div_lt_iff₀ hp,mul_comm,← div_lt_iff₀ hρ]
    exact hL.trans_le (Nat.cast_le.mpr (by omega))
  obtain ⟨x,rfl⟩ := drop_onto θ
  let z (i : Fin N) := round (x i * (Q:ℝ))
  let v (i : Fin N) := (z i : ℝ) / Q
  refine ⟨Q,by omega,dvd_mul_right _ _,dropT v,hu ?_,?_⟩
  · apply Metric.mem_ball.mpr
    rw [dist_comm]
    apply lt_of_le_of_lt _ hv
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    change dist (x i : Torus) (v i : Torus) ≤ _
    rw [dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
    apply (round_le _ 0).trans
    rw [Int.cast_zero,sub_zero,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,sub_mul]
    unfold v
    rw [div_mul_cancel₀ _ hp.ne']
    exact (abs_sub_round _).trans (by norm_num)
  rw [natCast_zsmul]
  funext i
  change Q • (v i : Torus) = 0
  unfold v
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨z i,by simp⟩

/-- Preserve a finite list of successful open shifts while closing the orbit. -/
theorem close_grid (θ : Fin N → Torus) {O : Set (Fin N → Torus)} (hop : IsOpen O)
    {S : Set ℕ} {B : ℕ} (hS : ∀ d ∈ S, d ≤ B ∧ d • θ ∈ O)
    {ρ : ℝ} (hθ : ‖θ‖ < ρ) {T : ℕ} (hT : 0 < T) :
    ∃ Q : ℕ, B < Q ∧ T ∣ Q ∧ ∃ a : Fin N → Torus, ‖a‖ < ρ ∧
      (Q:ℤ) • a = 0 ∧ ∀ d ∈ S, d • a ∈ O := by
  have hs : S.Finite := (Set.finite_Iic B).subset (fun _ hd => (hS _ hd).1)
  let : Fintype S := hs.fintype
  let U := {x : Fin N → Torus | ‖x‖ < ρ} ∩
    ⋂ d : S, (fun x : Fin N → Torus => d.val • x) ⁻¹' O
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun d => hop.preimage (continuous_const_smul _))
  obtain ⟨Q,hq,ht,a,⟨ha,hh⟩,he⟩ := grid_approx θ U hU
    ⟨hθ,Set.mem_iInter.mpr fun d => (hS d d.property).2⟩ hT B
  exact ⟨Q,hq,ht,a,ha,he,fun d hd => Set.mem_iInter.mp hh ⟨d,hd⟩⟩

end Katznelson.FiniteRotation
end
