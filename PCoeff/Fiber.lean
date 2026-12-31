module

public import PCoeff.Truncation

/-! # Bounding the mass of each fiber -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace PairEstimate
variable {F : Space d → ℝ} {g : Space d → Space d → ℝ} {R V : ℝ}
variable (H : PairEstimate g F R V)
include H


theorem slice_le (x : Space d) : (∫ y, trunc g F x y) ≤ (F x)^2 * V := by
  obtain ⟨U,hU,hf,hV,h⟩ := H.cover x
  have hi : Integrable (U.indicator (fun _ ↦ F x ^ 2)) volume :=
    (integrable_indicator_iff hU).mpr (integrableOn_const hf)
  refine (integral_mono (H.slice x) hi ?_).trans ?_
  · intro y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact min_le_left _ _
    rw [indicator_of_notMem hy,trunc_zero (not_ne_iff.mp (mt (h y) hy))]
  rw [integral_indicator_const _ hU,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)

theorem slice_cut (hV : 0 ≤ V) (x : Space d) :
    (∫ y, trunc g F x y) ≤ V * (cone R x*(F x)^2) := by
  rcases le_or_gt (‖x‖+1) R with hx|hx
  · have hc : 1 ≤ cone R x := le_max_of_le_right (by linarith)
    rw [mul_comm V,mul_assoc]
    exact (H.slice_le x).trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) hV) hc)
  have he : ∀ y, trunc g F x y = 0 :=
    fun y ↦ trunc_zero (not_ne_iff.mp (fun h ↦ hx.not_ge (H.support _ y h)))
  simp only [he,integral_zero]
  exact mul_nonneg hV (mul_nonneg (cone_nn _ _) (sq_nonneg _))

theorem bounded_integral (hV : 0 ≤ V) : (∫ x, ∫ y, trunc g F x y) ≤
    V * ∫ x, cone R x*(F x)^2 := by
  rw [← integral_const_mul]
  exact integral_mono H.trunc_prod.integral_prod_left
    ((cone_weight R (H.fc.pow 2)).const_mul V) (H.slice_cut hV)

end PairEstimate

end Radial

end PMix.Fixed
