module

public import PCoeff.IncidenceTent

/-! # A compact Lipschitz weight in the ambient space -/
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


def hood (R : ℝ) (x : Space k) := max (R-‖x‖) 0

theorem hood_nonneg (R : ℝ) (x : Space k) : 0 ≤ hood R x := le_max_right _ _

theorem hood_le (hR : 0 ≤ R) (x : Space k) : hood R x ≤ R :=
  max_le (sub_le_self _ (norm_nonneg _)) hR

theorem hood_zero (hx : x ∉ closedBall 0 R) : hood R x = 0 := by
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  exact max_eq_right (sub_nonpos.mpr hx.le)

theorem hood_lip (R : ℝ) (x y : Space k) :
    |hood R x - hood R y| ≤ ‖x-y‖ := by
  have h (x y : Space k) : hood R x - hood R y ≤ ‖x-y‖ := by
    rw [sub_le_iff_le_add,hood]
    apply max_le _ (add_nonneg (norm_nonneg _) (hood_nonneg _ _))
    have he : R-‖y‖ ≤ hood R y := le_max_left _ _
    have hu := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at hu
    linarith only [he,hu]
  rw [abs_le]
  exact ⟨neg_le.mpr (by rw [neg_sub,norm_sub_rev]; exact h y x), h x y⟩

theorem continuous_hood (R : ℝ) : Continuous (hood (k := k) R) := by
  unfold hood
  fun_prop

theorem hood_integrable {G : Space k → ℝ} (h : Continuous G) (R : ℝ) :
    Integrable (fun x ↦ hood R x * G x) := by
  apply ((continuous_hood _).mul h).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space k) R)
  intro x hx
  rw [Pi.mul_apply,hood_zero hx,zero_mul]

end Incidence

end PMix.Fixed
