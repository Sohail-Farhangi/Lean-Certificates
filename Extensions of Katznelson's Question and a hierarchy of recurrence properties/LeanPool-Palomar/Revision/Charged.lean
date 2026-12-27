module
public import Katznelson.Characters

/-! Signed monomials. The zeroth mode is the norm, so it detects the same zero set. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open scoped ComplexConjugate

def charged (n : ℤ) (a : ℂ) : ℂ :=
  if n = 0 then (‖a‖ : ℂ) else if n < 0 then conj (a^n.natAbs) else a^n.natAbs

theorem charged_zero (n : ℤ) : charged n 0 = 0 := by
  by_cases h : n = 0
  · simp [charged,h]
  simp [charged,h,zero_pow (Int.natAbs_ne_zero.mpr h)]

theorem charged_nonzero (n : ℤ) {a : ℂ} (ha : a ≠ 0) : charged n a ≠ 0 := by
  unfold charged
  split_ifs <;> simp [ha]

theorem charged_cont (n : ℤ) : Continuous (charged n) := by
  unfold charged
  split_ifs <;> fun_prop

theorem charged_step (n : ℤ) (a : ℂ) (s : Torus) :
    charged n (ch 1 s * a) = ch n s * charged n a := by
  unfold charged
  split_ifs with h h'
  · simp [h]
  · have hn : n = -(n.natAbs:ℤ) := by omega
    rw [mul_pow,map_mul,← ch_nat,← ch_neg,← hn]
  · have hn : (n.natAbs:ℤ) = n := by omega
    rw [mul_pow,← ch_nat,hn]

theorem combine {p : ℕ} (hp : 0 < p) (t : ℤ) :
    ch t (root p) * ch (-t) (root (p+1)) = ch t (root (p*(p+1))) := by
  rw [ch_neg,← ch_neg',← ch_add']
  congr 1
  unfold root
  rw [← AddCircle.coe_neg,← AddCircle.coe_add]
  congr 1
  push_cast
  field_simp
  ring

end Katznelson.CentralShift
end
