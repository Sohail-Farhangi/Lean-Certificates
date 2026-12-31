module

public import PCoeff.ProjectivePairs

/-! # Separating the two ball constants from the fixed geometry -/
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

variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d}
variable {C S b H U B V : ℝ} {m : ℕ} {D : γ → ι → ι → ℝ}


theorem front_bound (d : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    frontCost d H U A B ≤ frontCost d H U 1 1 * A*B := by
  unfold frontCost totalCost
  have ho : 0 ≤ startCost d (extent U) := mul_nonneg (cone_total _ _) (sq_nonneg _)
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hA)) (zero_le_one.trans hB))
    exact (le_mul_of_one_le_right ho hA).trans
      (le_mul_of_one_le_right (mul_nonneg ho (zero_le_one.trans hA)) hB)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hA)) (zero_le_one.trans hB))
  unfold stepCost
  apply le_of_eq
  ring

theorem pair_cost_bound (d : ℕ) (hC : 0 < C) (hU : 0 ≤ U) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    pairCost d C H U A B ≤ pairCost d C H U 1 1 * A*B := by
  have he := costScale_nn d hC hU
  have h := front_bound (H := H) (U := U) d hA hB
  unfold pairCost
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 2*costScale d C U*9*(2:ℝ)^d*(2:ℝ)^d)]

theorem pair_cost_nn (d : ℕ) (hC : 0 < C) (hU : 0 ≤ U) :
    0 ≤ pairCost d C H U A B := by
  have h : 0 ≤ frontCost d H U A B :=
    le_max_of_le_left (mul_nonneg (cone_total _ _) (sq_nonneg _))
  have he := costScale_nn d hC hU
  unfold pairCost
  positivity

end Radial

end PMix.Fixed
