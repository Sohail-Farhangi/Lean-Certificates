module

public import PCoeff.IncidenceEnergy

/-! # Movement of the difference transform inside a smoothing ball -/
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


theorem fluct_near (ha : a ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (h : |s-t| ≤ C * a^24) :
    |fluct (a^8) s - fluct (a^8) t| ≤ (5*C) * a := by
  have hp := ha.1
  rw [fluct,fluct,sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add (tent_lip _ _ _) (tent_lip _ _ _))).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right h (sq_nonneg _))
    (div_le_div_of_nonneg_right h (sq_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (power_le ha (by decide : 1 ≤ 8))
    (by positivity : 0 ≤ 5*C) |>.trans_eq (by rw [pow_one]))
  apply le_of_eq
  field_simp
  ring

theorem fluct_int [IsFiniteMeasure μ] (B : Kernel k) (hr : 0 < r) (y : Space k) :
    Integrable (fun x ↦ fluct r (B x y)) μ := by
  have h : Continuous (fun x ↦ fluct r (B x y)) :=
    (continuous_fluct r).comp (B.continuous.clm_apply continuous_const)
  exact Integrable.of_bound h.aestronglyMeasurable (2/r)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact fluct_bound hr _)

end Incidence

end PMix.Fixed
