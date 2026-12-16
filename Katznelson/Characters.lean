module
public import Katznelson.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Field.GeomSum

/-! The integer characters and finite orthogonality, for Section 3. -/
@[expose] public section
noncomputable section
namespace Katznelson
open scoped ComplexConjugate
open Finset

def ch (n : ℤ) (x : Torus) : ℂ := (n • x).toCircle

@[simp] theorem ch_0 (x : Torus) : ch 0 x = 1 := by simp [ch]
@[simp] theorem ch_zero (n : ℤ) : ch n 0 = 1 := by simp [ch]
@[simp] theorem ch_norm (n : ℤ) (x : Torus) : ‖ch n x‖ = 1 := by simp [ch]

theorem ch_cont (n : ℤ) : Continuous (ch n) :=
  (AddCircle.continuous_toCircle.comp (continuous_zsmul n)).subtype_val

theorem ch_add (m n : ℤ) (x : Torus) : ch (m+n) x = ch m x * ch n x := by
  simp only [ch, add_smul, AddCircle.toCircle_add,Circle.coe_mul]

theorem ch_add' (n : ℤ) (x y : Torus) : ch n (x+y) = ch n x * ch n y := by
  simp only [ch,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem ch_neg (n : ℤ) (x : Torus) : ch (-n) x = conj (ch n x) := by
  rw [ch,neg_smul, AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]; rfl

theorem ch_neg' (n : ℤ) (x : Torus) : ch n (-x) = conj (ch n x) := by
  rw [ch,smul_neg, AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]; rfl

theorem ch_one_ne {x : Torus} (hx : x ≠ 0) : ch 1 x ≠ 1 := by
  intro he
  apply hx
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [ch,one_smul,AddCircle.toCircle_zero,Circle.coe_one] using he

theorem ch_nat (n : ℕ) (x : Torus) : ch n x = ch 1 x ^ n := by
  simp only [ch,one_smul,natCast_zsmul,AddCircle.toCircle_nsmul,Circle.coe_pow]

def root (q : ℕ) : Torus := ((1/(q:ℝ) : ℝ) : Torus)

theorem root_order {q : ℕ} (hq : 0 < q) : q • root q = 0 := by
  rw [root,← AddCircle.coe_nsmul,nsmul_eq_mul, mul_one_div,div_self (by positivity)]
  exact AddCircle.coe_period _

theorem root_nonzero {q : ℕ} {n : ℤ} (hn : n ≠ 0) (h : n.natAbs < q) :
    n • root q ≠ 0 := by
  have hq : 0 < q := by omega
  intro he
  rw [root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div] at he
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one,eq_div_iff (by positivity)] at hz
  have he' : z*(q:ℤ) = n := by exact_mod_cast hz
  rcases lt_trichotomy z 0 with h'|h'|h'
  · have hl : z * (q:ℤ) ≤ -1 * (q:ℤ) := by gcongr; omega
    omega
  · rw [h',zero_mul] at he'
    exact hn he'.symm
  · have hl : 1 * (q:ℤ) ≤ z * (q:ℤ) := by gcongr; omega
    omega

theorem finite_orthogonal {q : ℕ} {n : ℤ} (h : n.natAbs < q) (hn : n ≠ 0) :
    ∑ k ∈ range q, ch n (k • root q) = 0 := by
  have e (k : ℕ) : ch n (k • root q) = ch 1 (n • root q) ^ k := by
    rw [← ch_nat,ch,ch,natCast_zsmul,smul_comm]
  have he := e q
  rw [root_order (by omega),ch_zero] at he
  simp_rw [e]
  rw [geom_sum_eq (ch_one_ne (root_nonzero hn h)),← he,sub_self,zero_div]

end Katznelson
end
