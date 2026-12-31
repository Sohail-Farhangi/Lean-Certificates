module

public import PCoeff.Carry

/-! # Absorbing the polynomial count of pencils in a roof exponent -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Real

def budget (B R : ℝ) := B*exp (B*R)

theorem budget_one {B R : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) : 1 ≤ budget B R :=
  one_le_mul_of_one_le_of_one_le hB (one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans hB) hR))

theorem budget_mono {B D R : ℝ} (hB : 0 ≤ B) (hD : B ≤ D) (hR : 0 ≤ R) :
    budget B R ≤ budget D R :=
  mul_le_mul hD (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hR))
    (exp_pos _).le (hB.trans hD)

def enlarged (B : ℝ) (n : ℕ) := max ((5*B)^n*B) ((n:ℝ)*B+B)

theorem enlarged_pos {B : ℝ} (hB : 0 < B) (n : ℕ) : 0 < enlarged B n :=
  lt_max_of_lt_left (by positivity)

theorem absorb_count {B R : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (n : ℕ) (t : ℝ) :
    (5*budget B R)^n * (budget B R * exp (-t)) ≤
      enlarged B n * exp (enlarged B n*R - t) := by
  rw [budget,← mul_assoc (5:ℝ),mul_pow,← Real.exp_nat_mul]
  have he : enlarged B n ≥ (n:ℝ)*B+B := le_max_right _ _
  have ha : enlarged B n ≥ (5*B)^n*B := le_max_left _ _
  have hp := enlarged_pos hB n
  rw [show (5*B)^n * exp (n*(B*R)) * (B * exp (B*R) * exp (-t)) =
    ((5*B)^n*B)*(exp (n*(B*R))*exp (B*R)*exp (-t)) by ring,← exp_add,← exp_add]
  exact mul_le_mul ha (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he hR]))
    (exp_pos _).le hp.le

end Pressure
end PMix.Fixed
