module
public import Katznelson.Quats

/-! The clock of order twenty in Lemma 14.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.ShortCover
open Spin

open scoped ComplexConjugate

def R := rot (root 20)
def E := ch 1 (root 20)
def L := E ^ 6

theorem period : E ^ 20 = 1 := by
  rw [E,← ch_nat,ch,natCast_zsmul,root_order (by decide)]
  simp

theorem halfway : E ^ 10 = -1 := by
  have h : (E ^ 10)^2 = (1:ℂ)^2 := by rw [← pow_mul,one_pow]; exact period
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ h).resolve_left
  rw [E,← ch_nat]
  have e : ch ((10:ℕ) : ℤ) (root 20) = ch 1 (((10:ℕ) : ℤ) • root 20) := by
    rw [ch,ch,one_smul]
  rw [e]
  exact ch_one_ne (root_nonzero (by decide) (by decide))

theorem re_neg {n : ℕ} (hn : 5 < n) (hn' : n < 15) : (E ^ n).re < 0 := by
  rw [E,← ch_nat,ch,natCast_zsmul,root,← AddCircle.coe_nsmul,nsmul_eq_mul,
    AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have h : (5:ℝ) < n := by exact_mod_cast hn
  have h' : (n:ℝ) < 15 := by exact_mod_cast hn'
  apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> norm_num <;>
    nlinarith [Real.pi_pos]

theorem Lre : L.re < 0 := re_neg (by decide) (by decide)
theorem Lfive : L ^ 5 = -1 := by
  rw [L,← pow_mul, show 6*5 = 20+10 by decide, pow_add,period,one_mul,halfway]

theorem Lnorm : L * conj L = 1 := by
  rw [Complex.mul_conj,← Complex.sq_norm,L,E,norm_pow,ch_norm,one_pow,one_pow,
    Complex.ofReal_one]

theorem Leq : L ^ 2 + 1 = (2 * (L.re : ℂ)) * L := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj]
  linear_combination -Lnorm

theorem Lnonreal : L.im ≠ 0 := by
  intro e
  have he : conj L = L := by apply Complex.ext <;> simp [e]
  have h := Lnorm
  rw [he,← pow_two,L,← pow_mul,E,← ch_nat] at h
  have hd : ch (((6*2:ℕ)) : ℤ) (root 20) = ch 1 ((((6*2:ℕ)) : ℤ) • root 20) := by
    rw [ch,ch,one_smul]
  rw [hd] at h
  exact ch_one_ne (root_nonzero (by decide) (by decide)) h

theorem coeff : 0 < 1 - 2 * L.re := by linarith [Lre]

end Katznelson.ShortCover
end
