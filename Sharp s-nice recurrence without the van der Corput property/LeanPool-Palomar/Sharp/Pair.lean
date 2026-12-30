module

public import Sharp.Scalar

/-! # Reverse hypercontractivity on one Boolean coordinate -/

@[expose] public section

noncomputable section
open Real

namespace Sharp

/-- Normalized two-point power mean. -/
def twoNorm (p x y : ℝ) := ((x^p + y^p) / 2) ^ p⁻¹

theorem twoNorm_nonneg {p x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ twoNorm p x y := by
  unfold twoNorm
  positivity

theorem twoNorm_symm (p x y : ℝ) : twoNorm p x y = twoNorm p y x := by
  unfold twoNorm
  rw [add_comm]

private lemma pair_norm_aux {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    (twoNorm p (a+b) (a-b))^2 ≤ a^2 - (1-p)*b^2 := by
  rcases (hb.trans hba).eq_or_lt with e|ha
  · have f : b = 0 := by linarith
    rw [← e, f]
    simp [twoNorm, zero_rpow hp.ne', zero_rpow (inv_ne_zero hp.ne')]
  have r : b/a ≤ 1 := (div_le_one ha).2 hba
  have s := scalar_bound hp hp' (div_nonneg hb ha.le) r
  have u := mul_le_mul_of_nonneg_left s (sq_nonneg a)
  have h₁ : a+b = a*(1+b/a) := by field_simp
  have h₂ : a-b = a*(1-b/a) := by field_simp
  unfold twoNorm
  rw [h₁,h₂,mul_rpow ha.le (by positivity),mul_rpow ha.le (sub_nonneg.mpr r),
    ← mul_add, mul_div_assoc, mul_rpow (rpow_nonneg ha.le _) (by
      have e := sub_nonneg.mpr r
      positivity), ← rpow_mul ha.le, mul_inv_cancel₀ hp.ne', rpow_one, mul_pow,
    ← rpow_mul_natCast (by have e := sub_nonneg.mpr r; positivity) p⁻¹ 2,
    show p⁻¹ * (↑(2 : ℕ) : ℝ) = 2/p by push_cast; ring]
  refine u.trans (le_of_eq ?_)
  field_simp


private lemma pair_norm {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hba : |b| ≤ a) :
    (twoNorm p (a+b) (a-b))^2 ≤ a^2 - (1-p)*b^2 := by
  have h := pair_norm_aux hp hp' (abs_nonneg b) hba
  rw [sq_abs] at h
  rcases le_total 0 b with hb|hb
  · rwa [abs_of_nonneg hb] at h
  · rw [abs_of_nonpos hb, ← sub_eq_add_neg, sub_neg_eq_add, twoNorm_symm] at h
    exact h

private lemma pair_lower {ρ a b c e : ℝ} (hr : |ρ| < 1)
    (hba : |b| ≤ a) (hec : |e| ≤ c) :
    twoNorm (1-|ρ|) (a+b) (a-b) * twoNorm (1-|ρ|) (c+e) (c-e) ≤
      a*c + ρ*b*e := by
  have hp := sub_pos.mpr hr
  have hp' : 1-|ρ| ≤ 1 := sub_le_self _ (abs_nonneg _)
  have f := pair_norm hp hp' hba
  have g := pair_norm hp hp' hec
  rw [sub_sub_cancel] at f g
  have h : |ρ| * |b| * |e| ≤ a*c := by
    gcongr
    · exact (abs_nonneg _).trans hba
    · exact (mul_le_of_le_one_left (abs_nonneg _) hr.le).trans hba
  have hv : a*c - |ρ| * |b| * |e| ≤ a*c + ρ*b*e := by
    rw [← abs_mul, ← abs_mul]
    linarith [neg_le_abs (ρ*b*e)]
  refine le_trans ?_ hv
  apply le_of_sq_le_sq _ (sub_nonneg.mpr h)
  rw [mul_pow]
  refine (mul_le_mul f g (sq_nonneg _) ((sq_nonneg _).trans f)).trans ?_
  have hsq : 0 ≤ |ρ| * (a * |e| - c * |b|)^2 :=
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  nth_rw 1 [← sq_abs b, ← sq_abs e]
  linarith only [hsq]


/-- Reverse hypercontractivity for the two by two transition kernel,
including a negatively correlated pair. -/
theorem two_point {ρ x y z w : ℝ} (hr : |ρ| < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    twoNorm (1-|ρ|) x y * twoNorm (1-|ρ|) z w ≤
      (x * ((1+ρ)/2*z + (1-ρ)/2*w) + y * ((1+ρ)/2*w + (1-ρ)/2*z))/2 := by
  have h := pair_lower hr
    (show |(x-y)/2| ≤ (x+y)/2 by rw [abs_le]; constructor <;> linarith)
    (show |(z-w)/2| ≤ (z+w)/2 by rw [abs_le]; constructor <;> linarith)
  rw [show (x+y)/2 + (x-y)/2 = x by ring, show (x+y)/2 - (x-y)/2 = y by ring,
      show (z+w)/2 + (z-w)/2 = z by ring, show (z+w)/2 - (z-w)/2 = w by ring] at h
  exact h.trans (le_of_eq (by ring))

end Sharp
