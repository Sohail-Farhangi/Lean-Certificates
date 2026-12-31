module

public import PCoeff.RankCost

/-! # Total displacement of arbitrary finite stacks -/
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


theorem iter_sum (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) (m : ℕ) :
    ∑ i, g (σ^[m] i) = ∑ i, g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    exact (Equiv.sum_comp σ (fun j ↦ g (σ^[m] j))).trans ih

theorem stack_sum (σ : Equiv.Perm (Fin n)) (g : Fin n → ℝ) (m : ℕ) :
    ∑ i, (∑ j ∈ Finset.range m, g (σ^[j] i)) = m * ∑ i, g i := by
  rw [Finset.sum_comm]
  simp [iter_sum]

theorem eliminates {a b K : ℝ} (h : ∀ m : ℕ, m*a ≤ K + m*b) : a ≤ b := by
  by_contra! hh
  obtain ⟨m,hm⟩ := exists_nat_gt (K/(a-b))
  have ht := (div_lt_iff₀ (sub_pos.mpr hh)).mp hm
  linarith only [h m,ht]

end RankBand

end PMix.Fixed
