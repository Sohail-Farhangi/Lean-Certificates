module

public import PCoeff.SmoothMass

/-! # Expressing a difference of smoothed averages with a positive kernel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
include hr hs


theorem smooth_diff (x : Space d) : smooth s x - smooth r x =
    ∫ u, outer r s u * detail r s (x+u) := by
  have he (u : Space d) : outer r s u * detail r s (x+u) =
      (bump s u*bump s (x+u) - bump r u*bump r (x+u)) +
      (bump r u*bump s (x+u) - bump s u*bump r (x+u)) := by
    unfold outer detail
    ring
  simp only [he]
  erw [integral_add ((mix_int hs s x).sub (mix_int hr r x))
    ((mix_int hr s x).sub (mix_int hs r x)),integral_sub (mix_int hs s x) (mix_int hr r x),
    integral_sub (mix_int hr s x) (mix_int hs r x),comm_bump r s x,sub_self,add_zero]
  rfl

include hsr in
theorem outer_weighted {f : Space d → ℝ} (h : Continuous f) :
    Integrable (fun x ↦ outer r s x*f x) volume := by
  exact loc_int ((outer_cont _ _).mul h) r
    fun _ hx ↦ mul_eq_zero_of_left (outer_zero hr hs hsr hx.le) _

include hsr in
theorem outer_jensen {f : Space d → ℝ} (h : Continuous f) :
    (∫ x, outer r s x * f x)^2 ≤ 2*(∫ x, outer r s x*(f x)^2) := by
  let c := (∫ x, outer r s x * f x)/2
  have hi := outer_weighted hr hs hsr h
  have hj : Integrable (fun x ↦ outer r s x*(f x)^2) volume := outer_weighted hr hs hsr (h.pow 2)
  have hh : 0 ≤ ∫ x, (outer r s x*(f x)^2-2*c*(outer r s x*f x)) + c^2 * outer r s x := by
    refine integral_nonneg (fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    linarith only [mul_nonneg (outer_pos hr hs x) (sq_nonneg (f x-c))]
  erw [integral_add (hj.sub (hi.const_mul (2*c))) ((outer_int hr hs d).const_mul (c^2)),
    integral_sub hj (hi.const_mul (2*c)),integral_const_mul,integral_const_mul,outer_two hr hs d] at hh
  dsimp only [c] at hh
  linarith only [hh]

end Radial

end PMix.Fixed
