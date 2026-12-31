module

public import PCoeff.IncidenceVolume

/-! # Positive tent kernels at dyadic scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


def tent (r t : ℝ) := max (r - |t|) 0 / r^2

theorem tent_nn (r t : ℝ) : 0 ≤ tent r t :=
  div_nonneg (le_max_right _ _) (sq_nonneg r)

theorem tent_bound (hr : 0 < r) (t : ℝ) : tent r t ≤ 1/r := by
  rw [tent,div_le_div_iff₀ (by positivity) hr,one_mul,sq]
  exact mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (abs_nonneg _)) hr.le) hr.le

theorem tent_zero (h : r ≤ |t|) : tent r t = 0 := by
  rw [tent,max_eq_right (sub_nonpos.mpr h),zero_div]

theorem tent_core (hr : 0 < r) (h : |t| ≤ r/2) : 1/(2*r) ≤ tent r t := by
  rw [tent,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h hr.le,
    mul_le_mul_of_nonneg_right (le_max_left (r-|t|) 0) hr.le]

theorem continuous_tent (r : ℝ) : Continuous (tent r) := by
  unfold tent
  fun_prop

theorem tent_lip (r a b : ℝ) : |tent r a - tent r b| ≤ |a-b|/r^2 := by
  rw [tent,tent,← sub_div,abs_div,abs_of_nonneg (sq_nonneg r)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := abs_sub_abs_le_abs_sub a b
  have h' := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm b a] at h'
  rw [abs_le]
  have hm := le_max_left (r-|a|) 0
  have hn := le_max_left (r-|b|) 0
  have ho := le_max_right (r-|a|) 0
  have hp := le_max_right (r-|b|) 0
  constructor
  · rcases max_choice (r-|b|) 0 with he|he <;> linarith [abs_nonneg (a-b)]
  rcases max_choice (r-|a|) 0 with he|he <;> linarith [abs_nonneg (a-b)]

end Incidence

end PMix.Fixed
