module

public import PCoeff.SmoothStep
public import PCoeff.PointTrace
public import PCoeff.Average

/-! # A finite trace estimate for a square-integrable function -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


theorem shift_weighted (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    {f : Space d → ℝ} (hf : Continuous f) (a : Space d) :
    Integrable (fun x ↦ outer r s (x-a)*(f x)^2) volume := by
  refine shift_int ?_ (-a) r ?_
  · apply Continuous.mul _ (hf.pow 2)
    unfold outer bump cone
    fun_prop
  intro x hx
  rw [← sub_eq_add_neg] at hx
  exact mul_eq_zero_of_left (outer_zero hr hs hsr hx.le) _

theorem center_jensen (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    {f : Space d → ℝ} (hf : Continuous f) (a : Space d) :
    (∫ u, outer r s u * f (a+u))^2 ≤
      2*∫ x, outer r s (x-a)*(f x)^2 := by
  conv_rhs => rhs; rw [← integral_add_left_eq_self _ a]
  simp only [add_sub_cancel_left]
  exact outer_jensen hr hs hsr (f := fun x ↦ f (a+x)) (hf.comp (by fun_prop))

theorem trace_avg (hr : 0 < r) (hP : P.Bound y r A)
    {f : Space d → ℝ} (hf : Continuous f) (hi : Integrable (fun x ↦ f x ^ 2) volume) :
    P.avg (fun i ↦ (∫ u, outer r (r/256) u * f (y i+u))^2) ≤
      traceConst d * A * ∫ x, f x^2 := by
  have hs : 0 < r/256 := by positivity
  have hsr : r/256 ≤ r := by linarith
  have hi' := fun i ↦ shift_weighted hr hs hsr hf (y i)
  refine (P.mono (fun i ↦ center_jensen hr hs hsr hf (y i))).trans ?_
  rw [P.left,← P.avg_integral hi',← integral_const_mul,← integral_const_mul]
  refine integral_mono ((P.avg_int hi').const_mul _) (hi.const_mul _) (fun x ↦ ?_)
  dsimp only
  rw [P.right,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (point_trace hr hP x) (sq_nonneg _)

end Radial

end PMix.Fixed
