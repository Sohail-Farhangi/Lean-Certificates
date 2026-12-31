module

public import PCoeff.LineMatrix
public import PCoeff.ProductPivot

/-! # Writing the level residual as the required matrix product -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

variable {x' y' : Fin k → ℝ} {U R : ℝ}


def formBound (p : Rows (Fin k)) := ∑ i, ∑ j, |form p i j|

theorem formBound_nn (p : Rows (Fin k)) : 0 ≤ formBound p :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

theorem form_le (p : Rows (Fin k)) (i j : Fin k) : |form p i j| ≤ formBound p :=
  (single_le_sum (f:=fun j ↦ |form p i j|) (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun i ↦ ∑ j, |form p i j|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i))

theorem defect_bound (p : Rows (Fin k)) (hu : U ∈ Set.Ioo (0:ℝ) 1)
    {A : Mat k} (ha : ∀ i j, |(A i j:ℝ)| ≤ R) (i j : Fin k) :
    |defect p U A i j| ≤ R + formBound p := by
  rw [defect,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (ha i j) ?_)
  rw [abs_mul,abs_of_pos hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2.le).trans (form_le p _ _)

end Pencil

end PMix.Fixed
