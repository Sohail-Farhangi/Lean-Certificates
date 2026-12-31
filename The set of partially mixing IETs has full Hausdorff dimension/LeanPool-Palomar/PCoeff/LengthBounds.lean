module

public import PCoeff.ColumnLength
public import PMix.ReturnSpread

/-! # Products and a lower bound after a positive factor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


theorem length_upper (hu : Walk p v q) (l : List (Arrow (Fin k))) :
    length (l++v) ≤ length l * length v := by
  rw [length,show length v = ∑ j, final v 1 j by rfl,final_append,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change (final l 1 ᵥ* product ℝ v) j ≤ length l * final v 1 j
  rw [show final v 1 j = ∑ i, product ℝ v i j by simp [final,vecMul,dotProduct],
    Finset.mul_sum]
  simp only [vecMul,dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (component l i)
    (hu.positiveColumns.nonneg i j)

theorem final_lower (ha : ∀ i j, 0 < product ℝ A i j)
    (l : List (Arrow (Fin k))) (j : Fin k) :
    length l ≤ final (l++A) 1 j := by
  rw [final_append]
  exact Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right
    ((final_tall (tall_one _) l).pos i).le (one_le_product (ha i j))

theorem length_boost (ha : ∀ i j, 0 < product ℝ A i j)
    (l : List (Arrow (Fin k))) :
    (k:ℝ) * length l ≤ length (l++A) := by
  unfold length
  simpa only [length,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun j _ ↦ final_lower ha l j

theorem length_mono (l v : List (Arrow (Fin k))) : length l ≤ length (l++v) :=
  Finset.sum_le_sum fun i _ ↦ final_prefix _ _ i

theorem length_lower (hu : Walk p v q) (hA : Walk r A r)
    (ha : ∀ i j, 0 < product ℝ A i j) (l : List (Arrow (Fin k))) :
    length (l++A) * length v ≤ length (l++A++v) * length A := by
  have he : length l * length v ≤ length (l++A++v) := by
    rw [show length v = ∑ j, final v 1 j by rfl,Finset.mul_sum,
      show length (l++A++v) = ∑ j, final (l++A++v) 1 j by rfl,final_append]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show final v 1 j = ∑ i, product ℝ v i j by simp [final,vecMul,dotProduct],
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (final_lower ha l i) (hu.positiveColumns.nonneg i j)
  refine (mul_le_mul_of_nonneg_right (length_upper hA l)
    ((Nat.cast_nonneg _).trans (length_ge v))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he ((Nat.cast_nonneg _).trans (length_ge A))

end Speed

end PMix.Fixed
