module

public import PCoeff.PairIntegral

/-! # Two-range estimate for the displacement integral -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
include hr hs hsr


theorem paired_bound (R t : ℝ) (a : Space d) {B : ℝ}
    (h : ∀ u : Space d, |∫ z, cone R z * detail r s (u+t • z)| ≤ B) :
    |paired r s R t a| ≤ 2*B := by
  have hi := (paired_int hr hs hsr R t a).integral_prod_right
  change Integrable (fun x ↦ ∫ z, detail r s x * (cone R z * detail r s (x+a+t • z))) volume at hi
  simp only [integral_const_mul] at hi
  rw [paired_swap hr hs hsr,← outer_two hr hs d,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs ((outer_int hr hs d).mul_const B) ?_)
  intro x
  dsimp only
  rw [abs_mul]
  exact mul_le_mul (detail_abs hr hs _) (h _) (abs_nonneg _) (outer_pos hr hs _)

theorem paired_empty {R t : ℝ} {a : Space d} (h : 2*r + |t| * R ≤ ‖a‖) :
    paired r s R t a = 0 := by
  rw [paired_swap hr hs hsr]
  suffices hf : ∀ x, detail r s x * (∫ z, cone R z * detail r s (x+a+t • z)) = 0 by
    simp [hf]
  intro x
  rcases le_or_gt r ‖x‖ with hx|hx
  · rw [detail_zero hr hs hsr hx,zero_mul]
  have h' := norm_sub_le (x+a) x
  rw [add_sub_cancel_left] at h'
  rw [line_empty hr hs hsr (by linarith only [h,h',hx]),mul_zero]

theorem paired_cancel (R : ℝ) {t : ℝ} (ht : t ≠ 0) (a : Space d) :
    |paired r s R t a| ≤ 2*(r/|t| * ((|t|^d)⁻¹ * 2)) :=
  paired_bound hr hs hsr R t a (line_cancel hr hs hsr ht R)

theorem paired_crude (R t : ℝ) (a : Space d) :
    |paired r s R t a| ≤
      2*(((s^d * unit d)⁻¹ + (r^d * unit d)⁻¹) * (∫ z : Space d, cone R z)) :=
  paired_bound hr hs hsr R t a (line_crude hr hs R t)

end Radial

end PMix.Fixed
