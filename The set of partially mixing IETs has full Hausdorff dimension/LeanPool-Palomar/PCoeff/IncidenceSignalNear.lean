module

public import PCoeff.IncidenceNear
public import PCoeff.IncidenceSquare

/-! # A uniform comparison between adjacent smoothing scales -/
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


theorem signal_near [IsFiniteMeasure μ] (ha : a ∈ Ioc (0:ℝ) 1)
    (hB : ‖B‖ ≤ M) (hm : μ.real univ ≤ 1)
    (hs : ∀ᵐ x ∂μ, x ∈ closedBall 0 R) (hR : 0 ≤ R) (hz : z ∈ closedBall y (a^24)) :
    |signal B μ (a^8) y - signal B μ (a^8) z| ≤ 5*(M*R)*a := by
  have hM := (norm_nonneg B).trans hB
  have hp := ha.1
  have hi := fluct_int (μ := μ) B (pow_pos hp 8)
  rw [signal,signal,← integral_sub (hi _) (hi _)]
  have hb : (∫ _ : Space k, 5*(M*R)*a ∂μ) ≤ 5*(M*R)*a := by
    rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) hm
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) ?_).trans hb)
  filter_upwards [hs] with x hx
  rw [mem_closedBall,dist_zero_right] at hx
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
  apply fluct_near ha (by positivity)
  rw [← map_sub,← Real.norm_eq_abs]
  exact ((B x).le_opNorm _).trans (mul_le_mul
    ((B.le_opNorm x).trans (mul_le_mul hB hx (norm_nonneg _) hM)) hz
      (norm_nonneg _) (by positivity))

end Incidence

end PMix.Fixed
