module

public import PCoeff.IncidenceNear

/-! # Auxiliary integrability estimates for the score kernels -/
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

variable {B : Kernel k}


theorem signal_int [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : Kernel k) (hr : 0 < r) : Integrable (signal B μ r) ν := by
  have ht : Continuous (fun z : Space k × Space k ↦ fluct r (B z.1 z.2)) :=
    (continuous_fluct r).comp ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hi : Integrable (fun z : Space k × Space k ↦ fluct r (B z.1 z.2)) (μ.prod ν) :=
    Integrable.of_bound ht.aestronglyMeasurable (2/r)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact fluct_bound hr _)
  exact hi.integral_prod_right

theorem energy_nn (B : Kernel k) (μ : Measure (Space k)) (R r : ℝ) (y : Space k) :
    0 ≤ energy B μ R r y := mul_nonneg (hood_nonneg _ _) (sq_nonneg _)

theorem in_hood (hy : y ∈ closedBall (0 : Space k) R) (hz : z ∈ closedBall y t)
    (ht : t ≤ 1) : 1 ≤ hood (R+2) z := by
  have hn : ‖z‖ ≤ 1+R := by
    rw [← dist_zero_right]
    exact (dist_triangle z y 0).trans (add_le_add ((mem_closedBall.mp hz).trans ht) hy)
  exact le_max_of_le_left (by linarith only [hn])

theorem young (ha : 0 < a) (hs : |s-t| ≤ c*a) (ht : 1 ≤ b) :
    |s| - (1+c)*a ≤ (b*t^2) / a := by
  have he : |s| ≤ |t| + c*a := by
    simpa only [sub_add_cancel,add_comm (c*a)] using (abs_add_le (s-t) t).trans (add_le_add hs le_rfl)
  rw [le_div_iff₀ ha]
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) ht)
  nlinarith only [mul_le_mul_of_nonneg_right he ha.le,sq_nonneg (|t|-a),sq_abs t,
    mul_nonneg (abs_nonneg t) ha.le]

end Incidence

end PMix.Fixed
