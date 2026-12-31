module

public import PCoeff.LineForm
public import PCoeff.LineResidual
public import PCoeff.WidthBounds

/-! # The signed level residual at the physical entry widths -/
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


variable {l : List (Arrow (Fin k))}

theorem residual_pair (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (U : ℝ) (y : Fin k → ℝ) :
    ∃ A : Mat k, (∀ i j, |(A i j : ℝ)| ≤ sizeBound p N) ∧
      residual p v U x y = y ⬝ᵥ (defect p U A *ᵥ x) := by
  obtain ⟨A,ha,he⟩ := loss_pair hp hx hn y
  refine ⟨A,ha,?_⟩
  rw [residual,he,defect,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
    dotProduct_mulVec y (form p),applied]
  rfl

theorem post_bound {A : Matrix (Fin k) (Fin k) ℝ} (h : Walk p l p)
    (hR : 0 ≤ R) (ha : ∀ i j, |A i j| ≤ R) (i j : Fin k) :
    |(A * product ℝ l) i j| ≤ R * Speed.length l := by
  rw [Matrix.mul_apply,Speed.length_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j ↦ ∑ i, product ℝ l i j)
      (fun j _ ↦ sum_nonneg fun i _ ↦ h.positiveColumns.nonneg i j) (mem_univ j)) hR)
  rw [mul_sum]
  refine sum_le_sum fun t _ ↦ ?_
  rw [abs_mul,abs_of_nonneg (h.positiveColumns.nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (ha i t) (h.positiveColumns.nonneg _ _)

end Pencil

end PMix.Fixed
