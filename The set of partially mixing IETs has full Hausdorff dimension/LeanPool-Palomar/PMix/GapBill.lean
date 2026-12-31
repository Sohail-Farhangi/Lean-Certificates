module

public import PMix.AffineLine

/-! # Power-law charges for gaps between successive retained tests -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge Real
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z : Row k} {δ B C r t η θ x y : ℝ}

theorem inverse_transfer (ht : 0 ≤ θ) (hx : 0 < x)
    (hc : 0 < C) (he : x ≤ C * y) :
    y ^ (-θ) ≤ x ^ (-θ) * C ^ θ := by
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hx hc)
    ((div_le_iff₀ hc).mpr (he.trans_eq (mul_comm _ _))) (neg_nonpos.mpr ht)
  rwa [Real.div_rpow hx.le hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at h

theorem one_le_cost (hh : Direction δ h) (hθ : 0 ≤ θ) (he : ‖z - t • h‖ ≤ η)
    (hη : η ≤ 1/2) (hp : 0 < altitude h z) : 1 ≤ cost θ h z := by
  have hu := hh.at_most t z
  have hb : altitude h z ≤ 1 := by linarith
  simpa only [Real.one_rpow,cost] using Real.rpow_le_rpow_of_nonpos hp hb (neg_nonpos.mpr hθ)

def bill (k : ℕ) (θ K B : ℝ) := ((k:ℝ) + θ) * log (3*K*B)

theorem bill_nonneg (k : ℕ) (ht : 0 ≤ θ) (hc : 1 ≤ C) (hb : 1 ≤ B) :
    0 ≤ bill k θ C B :=
  mul_nonneg (add_nonneg (Nat.cast_nonneg _) ht)
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hb))

theorem bill_bound (k : ℕ) (ht : 0 ≤ θ) (hc : 1 ≤ C) (hb : 1 ≤ B)
    {n : ℕ} (hn : 0 < n) :
    (2*(C*B^n)+1)^k * (C*B^n)^θ ≤ exp (bill k θ C B * n) := by
  have h₁ : 1 ≤ C*B^n := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb)
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ : 1 ≤ 3*C := one_le_mul_of_one_le_of_one_le (by norm_num) hc
  have hb' := zero_lt_one.trans_le hb
  have h₄ : 3*(C*B^n) ≤ (3*C*B)^n := by
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h₃ hn.ne') (pow_nonneg hb'.le n)
  have h₅ := mul_pos (zero_lt_one.trans_le h₃) hb'
  let r := (3*C*B)^n
  have hr : 0 < r := pow_pos h₅ _
  have hl : 2*(C*B^n)+1 ≤ r := (by linarith only [h₁] : 2*(C*B^n)+1 ≤ 3*(C*B^n)).trans h₄
  have hj : C*B^n ≤ r := (by linarith only [h₁] : C*B^n ≤ 3*(C*B^n)).trans h₄
  calc
    _ ≤ r^k * r^θ := mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
      (Real.rpow_le_rpow h₂.le hj ht) (Real.rpow_nonneg h₂.le _) (pow_nonneg hr.le _)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hr,Real.rpow_def_of_pos hr]
      unfold r bill
      rw [Real.log_pow]
      congr 1
      ring

end PMix.Window
