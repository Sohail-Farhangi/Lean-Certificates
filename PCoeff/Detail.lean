module

public import PCoeff.Bump
public import PCoeff.CompactSupport

/-! # Differences of normalized balls and a positive majorant -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}


def detail (r s : ℝ) (x : Space d) := bump s x - bump r x
def outer (r s : ℝ) (x : Space d) := bump s x + bump r x

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
theorem detail_cont (r s : ℝ) : Continuous (detail (d := d) r s) :=
  (bump_cont _).sub (bump_cont _)
theorem outer_cont (r s : ℝ) : Continuous (outer (d := d) r s) :=
  (bump_cont _).add (bump_cont _)

include hr hs

theorem outer_pos (x : Space d) : 0 ≤ outer r s x :=
  add_nonneg (bump_bounds hs x).1 (bump_bounds hr x).1

theorem detail_abs (x : Space d) : |detail r s x| ≤ outer r s x := by
  unfold detail
  exact abs_le.mpr (by
    unfold outer
    constructor <;> linarith only [(bump_bounds hr x).1,(bump_bounds hs x).1])

theorem detail_int (d : ℕ) : Integrable (detail (d := d) r s) volume :=
  (bump_int d hs).sub (bump_int d hr)
theorem outer_int (d : ℕ) : Integrable (outer (d := d) r s) volume :=
  (bump_int d hs).add (bump_int d hr)

theorem outer_two (d : ℕ) : (∫ x : Space d, outer r s x) = 2 := by
  unfold outer
  rw [integral_add (bump_int _ hs) (bump_int _ hr),bump_one _ hr,bump_one _ hs]
  norm_num

theorem detail_nil (d : ℕ) : (∫ x : Space d, detail r s x) = 0 := by
  unfold detail
  rw [integral_sub (bump_int _ hs) (bump_int _ hr),bump_one _ hr,bump_one _ hs,sub_self]

include hsr

theorem outer_zero {x : Space d} (hx : r ≤ ‖x‖) : outer r s x = 0 := by
  unfold outer
  rw [bump_zero hr hx,bump_zero hs (hsr.trans hx),zero_add]

theorem detail_zero {x : Space d} (hx : r ≤ ‖x‖) : detail r s x = 0 := by
  unfold detail
  rw [bump_zero hr hx,bump_zero hs (hsr.trans hx),sub_zero]

end Radial

end PMix.Fixed
