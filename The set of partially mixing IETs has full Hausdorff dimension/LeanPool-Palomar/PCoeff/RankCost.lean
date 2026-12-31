module

public import PCoeff.RankWander

/-! # Accumulated losses along a finite permutation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}


def cost (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (i : Fin n) (m : ℕ) :=
  ∑ j ∈ Finset.range m, δ (σ^[j] i)

theorem cost_mono (σ : Equiv.Perm (Fin n)) (h : ∀ i, 0 ≤ δ i) (i : Fin n) :
    Monotone (cost σ δ i) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ h _

theorem cost_succ (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (i m) :
    cost σ δ i (m+1) = cost σ δ i m + δ (σ^[m] i) :=
  Finset.sum_range_succ _ _

theorem cost_add (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (i m l) :
    cost σ δ i (m+l) = cost σ δ i m + cost σ δ (σ^[m] i) l := by
  rw [cost,cost,cost,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [add_comm,Function.iterate_add_apply]

def Wandering (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (G : Fin n → Set ℝ) :=
  ∀ i a, a ∈ G i → ∀ m, a-cost σ δ i (m+1) ∉ G (σ^[m+1] i)

end RankBand

end PMix.Fixed
