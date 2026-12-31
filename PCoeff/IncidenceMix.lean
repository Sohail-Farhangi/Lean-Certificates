module

public import PCoeff.IncidenceCrude

/-! # Cancellation of parallel translates in a dyadic difference -/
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


def mixed (R r : ℝ) (f g : Space k →L[ℝ] ℝ) (t : ℝ) (x : Space k) :=
  hood R x * (fluct r (f x) * tent (r/2) (g x - t))

theorem mixed_int (R r : ℝ) (f g : Space k →L[ℝ] ℝ) (t : ℝ) :
    Integrable (mixed R r f g t) :=
  hood_integrable (((continuous_fluct _).comp f.continuous).mul
    ((continuous_tent _).comp (g.continuous.sub continuous_const))) _

def changeAt (R r : ℝ) (f g : Space k →L[ℝ] ℝ) (t : ℝ) :=
  (∫ x, mixed R r f g t x) - ∫ x, mixed R r f g 0 x

theorem correlation_mix (hr : 0 < r) (R : ℝ) (f g : Space k →L[ℝ] ℝ) :
    4 * correlation R r f g = changeAt R r f g (r/2) + changeAt R r f g (-(r/2)) := by
  have hi := mixed_int R r f g
  have hd (t) : Integrable (fun x ↦ mixed R r f g t x - mixed R r f g 0 x) :=
    (hi _).sub (hi _)
  rw [correlation,← integral_const_mul,changeAt,changeAt,← integral_sub (hi _) (hi _),
    ← integral_sub (hi _) (hi _),← integral_add (hd _) (hd _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mixed,sub_neg_eq_add,sub_zero]
  rw [show (4:ℝ) * (hood R x * (fluct r (f x) * fluct r (g x))) =
    hood R x * (fluct r (f x) * (4*fluct r (g x))) by ring,fluct_identity hr]
  ring

theorem shift_change (hf : f w = 0) (hg : g w = 1) (R r t : ℝ) :
    changeAt R r f g t = ∫ x, (hood R (x+t • w) - hood R x) *
      (fluct r (f x) * tent (r/2) (g x)) := by
  have hi := mixed_int R r f g
  rw [changeAt,← integral_add_right_eq_self (mixed R r f g t) (t • w),
    ← integral_sub ((hi _).comp_add_right _) (hi _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by simp [mixed,map_add,hf,hg,sub_mul]

end Incidence

end PMix.Fixed
