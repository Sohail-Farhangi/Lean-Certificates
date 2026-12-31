module

public import PCoeff.ShiftTube

/-! # Borel source tests for a finite union of graphs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shift
open Finset
variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A B : Set ℝ} {N : ℕ}

def mass (N : ℕ) (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) (j : ℕ) :=
  μ.real (A ∩ tube T N (q j) (δ j))

theorem mass_union (N : ℕ) (hT : Measurable T) (q : ℕ → ℕ) (δ : ℕ → ℝ)
    (hB : MeasurableSet B) (hd : Disjoint A B) :
    mass N T q δ (A ∪ B) = mass N T q δ A + mass N T q δ B := by
  funext j
  unfold mass
  rw [union_inter_distrib_right, Pi.add_apply]
  exact measureReal_union (hd.mono inter_subset_left inter_subset_left)
    (hB.inter (tube_meas hT _ _ _))

theorem mass_below (N : ℕ) (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (mass N T q δ A) :=
  isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (.of_forall fun _ ↦ measureReal_nonneg)

theorem mass_above (N : ℕ) (T : ℝ → ℝ) (q : ℕ → ℕ) (δ : ℕ → ℝ) (A : Set ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (mass N T q δ A) :=
  isBoundedUnder_of_eventually_le (a := μ.real A)
    (.of_forall fun _ ↦ measureReal_mono inter_subset_left)


end Shift

end PMix.Fixed
