module

public import PCoeff.StopScales

/-! # Constants uniform over the stopping window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real
variable {C H U K p δ : ℝ}

variable {r W B : ℝ} {n : ℕ}


def stopping (n : ℕ) (W B : ℝ) := Icc ((n:ℝ)/2-W) ((n:ℝ)/2+B)
def enlarge (C W B : ℝ) := C * exp (W+B)

theorem enlarge_pos (hC : 0 < C) (W B : ℝ) : 0 < enlarge C W B :=
  mul_pos hC (exp_pos _)

theorem stop_above (hr : r ∈ stopping n W B) (hC : 0 < C) (hW : 0 ≤ W) :
    C * exp r ≤ enlarge C W B * fsize n := by
  rw [enlarge,fsize,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hr.2])) hC.le

theorem stop_below (hr : r ∈ stopping n W B) (hC : 0 < C) (hB : 0 ≤ B) :
    fsize n / enlarge C W B ≤ exp r / C := by
  rw [fsize,div_le_div_iff₀ (enlarge_pos hC _ _) hC, enlarge,mul_comm C,
    ← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hr.1])) hC.le

theorem stop_thin (hr : r ∈ stopping n W B) (hC : 0 < C) (hB : 0 ≤ B) :
    C * exp (-r) ≤ enlarge C W B * fsize n * bsize n := by
  have he : exp (-(n:ℝ)) ≤ bsize n :=
    le_mul_of_one_le_left (exp_pos _).le (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (enlarge_pos hC _ _).le (exp_pos _).le))
  rw [enlarge,fsize,mul_assoc,mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hr.1])) hC.le

theorem stop_weight (hr : r ∈ stopping n W B) (hp : 0 ≤ p) :
    exp (-p*r) ≤ exp (p*W) * exp (-p*(n:ℝ)/2) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hr.1 hp]

end Radial

end PMix.Fixed
