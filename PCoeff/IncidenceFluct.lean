module

public import PCoeff.IncidenceTent

/-! # Dyadic cancellation as an exact translation identity -/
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


theorem roof_identity (hr : 0 < r) (t : ℝ) :
    max (r-|t|) 0 =
      max (r/2-|t-r/2|) 0 + 2*max (r/2-|t|) 0 + max (r/2-|t+r/2|) 0 := by
  simp only [abs_eq_max_neg]
  grind

def fluct (r t : ℝ) := tent r t - tent (r/2) t

theorem fluct_identity (hr : 0 < r) (t : ℝ) :
    4 * fluct r t = tent (r/2) (t-r/2) - 2*tent (r/2) t + tent (r/2) (t+r/2) := by
  unfold fluct tent
  rw [roof_identity hr]
  field_simp
  ring

theorem continuous_fluct (r : ℝ) : Continuous (fluct r) :=
  (continuous_tent r).sub (continuous_tent _)

theorem fluct_zero (hr : 0 < r) (h : r ≤ |t|) : fluct r t = 0 := by
  rw [fluct,tent_zero h,tent_zero (half_le_self hr.le |>.trans h),sub_self]

theorem fluct_bound (hr : 0 < r) (t : ℝ) : |fluct r t| ≤ 2/r := by
  have he := tent_bound (half_pos hr) t
  rw [show 1/(r/2) = 2/r by ring] at he
  have ht := (tent_bound hr t).trans (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hr.le)
  rw [fluct,abs_le]
  constructor <;> linarith only [he,ht,tent_nn r t,tent_nn (r/2) t]

end Incidence

end PMix.Fixed
