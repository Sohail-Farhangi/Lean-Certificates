module

public import PMix.ProbeBound

/-! # A large lag and small early shifts force mass in the window -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


theorem up_plus (j d : ℕ) : up (j+d) = up d * up j := by
  simp [up,step,Nat.cast_add,mul_inv_rev]

omit [CompleteSpace H] in
theorem difference_cost (f : H) (j d : ℕ) :
    ‖(f - U (up d) f) - (U (up j) f - U (up (j+d)) f)‖ ≤
      2 * ‖U (up j) f - f‖ := by
  rw [up_plus,map_mul,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  change ‖f - U (up j) f‖ + ‖U (up d) f - U (up d) (U (up j) f)‖ ≤ _
  rw [← map_sub,(U (up d)).norm_map,norm_sub_rev f,two_mul]

omit [CompleteSpace H] in
theorem norm_test (f : H) (l d : ℕ) {ε : ℝ}
    (h : 4*ε < ‖U (up d) f - f‖) (hs : ∀ j < l, ‖U (up j) f - f‖ ≤ ε) :
    l * (2 * ε) ≤ ‖tested U l d f‖ := by
  have hh := sum_le_sum (s := range l) (fun j hj ↦ (difference_cost U f j d).trans
    (mul_le_mul_of_nonneg_left (hs _ (mem_range.mp hj)) (by norm_num)))
  have hu := (norm_sum_le _ _).trans hh
  rw [sum_sub_distrib,sum_const,card_range,sum_const,card_range,nsmul_eq_mul] at hu
  have hv := (norm_sub_norm_le _ _).trans hu
  rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul,Complex.norm_natCast,norm_sub_rev f] at hv
  unfold tested
  linarith only [hv,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg l)]

theorem mass_test (f : H) {l d : ℕ} {ε : ℝ} (he : 0 < ε) (hl : 0 < l)
    (hf : ‖f‖^2 ≤ 1) (h : 4*ε < ‖U (up d) f - f‖)
    (hs : ∀ j < l, ‖U (up j) f - f‖ ≤ ε) :
    ε^2/2 ≤ (law U f).real (window l d ε) := by
  have hu := pow_le_pow_left₀ (by positivity) (norm_test U f l d h hs) 2
  have hv := probe_bound U l d ε f
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < l^2 by positivity)
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hf (sq_nonneg ((l:ℝ)*ε)),
    mul_nonneg (sq_nonneg (l:ℝ)) (sq_nonneg ε)]

end PMix.Motion
