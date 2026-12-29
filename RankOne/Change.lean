module

public import RankOne.Weighted

/-!
# Control the change of absolute value

The current and next difference polynomials have the same squared
norm. A one-sided upper bound on the model and the weighted error
estimate now bound the distance between their absolute values. The
choice of the rate makes these distances summable.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

/-- Young's inequality with a free scale. We keep the difference of
the two masses so it will cancel after integration. -/
lemma step_arith (a b e r : ℝ) (hb : 0 ≤ b)
    (hh : b ≤ a + r^2*a + e) :
    r^2*(a-b)^2 + r^2*b^2 ≤ r^2*a^2 + r^4*(a^2+b^2) + r^4*b^2 + e^2 := by
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*r^2*b by positivity)
  linarith only [h,sq_nonneg (r^2*b-e),sq_nonneg (r^2*(a-b))]

def changeWave (A P : Wave) : Wave := fun x ↦ A x * (1 - (‖P x‖ : ℂ))

@[fun_prop] lemma change_cont {A P : Wave} (ha : Continuous A) (hp : Continuous P) :
    Continuous (changeWave A P) := by unfold changeWave; fun_prop

lemma change_norm (A P : Wave) (x : T) :
    ‖changeWave A P x‖^2 = (‖A x‖ - ‖(A*P) x‖)^2 := by
  rw [changeWave,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,Pi.mul_apply,norm_mul]
  ring

theorem mass_change {A P V : Wave} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : Continuous A) (hp : Continuous P) (hv : Continuous V)
    (hA : mass A = 2) (hP : mass (A*P) = 2)
    (hV : ∀ x, ‖V x‖ ≤ 1+r^4) (hE : mass (A*(P-V)) ≤ r^4) :
    mass (changeWave A P) ≤ (3*r)^2 := by
  have hr2 : r^4 ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by decide)
  have he (x : T) : ‖(A*P) x‖ ≤ ‖A x‖ + r^2*‖A x‖ + ‖(A*(P-V)) x‖ := by
    simp only [Pi.mul_apply,Pi.sub_apply]
    have hh := norm_sub_le (A x * V x) (-(A x*(P x-V x)))
    rw [sub_neg_eq_add,← mul_add,add_sub_cancel,norm_neg, norm_mul (A x) (V x)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left ((hV x).trans (by linarith : 1+r^4 ≤ 1+r^2))
      (norm_nonneg (A x))]
  have hbig : r^2*mass (changeWave A P) + r^2*mass (A*P) ≤
      r^2*mass A + r^4*(mass A+mass (A*P)) + r^4*mass (A*P) + mass (A*(P-V)) := by
    calc
      _ = ∫ x, r^2*‖changeWave A P x‖^2 + r^2*‖(A*P) x‖^2 ∂haar := by
        rw [integral_add,integral_const_mul,integral_const_mul]
        · rfl
        all_goals exact ck_int (by fun_prop)
      _ ≤ ∫ x, r^2*‖A x‖^2 + r^4*(‖A x‖^2+‖(A*P) x‖^2)
             + r^4*‖(A*P) x‖^2 + ‖(A*(P-V)) x‖^2 ∂haar := by
        apply integral_mono (ck_int (by fun_prop)) (ck_int (by fun_prop))
        intro x
        simp only [change_norm]
        exact step_arith _ _ _ _ (norm_nonneg _) (he x)
      _ = _ := by
        rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
          integral_const_mul,integral_add]
        · rfl
        all_goals exact ck_int (by fun_prop)
  rw [hA,hP] at hbig
  apply (mul_le_mul_iff_right₀ (show 0 < r^2 by positivity)).mp
  linarith only [hbig,hE,show 0 ≤ r^4 by positivity]

namespace Recipe

variable (R : Recipe)

lemma change_mass {s n : ℕ} (hs : s ≤ n) :
    mass (changeWave (R.W s n) (R.P n)) ≤ (3*rate n)^2 := by
  apply mass_change (rate_pos n) (rate_le n) (R.W_band hs).cont (R.P_band n).cont
    (R.V_cont n) (R.W_mass hs) _ (R.V_bound n) (R.weighted hs)
  rw [mul_comm, ← R.W_next hs, R.W_mass (hs.trans (Nat.le_succ _))]

end Recipe
end RankOne
