module

public import PCoeff.IslandCount

/-! # Equivalence with the variable-prescription sparsity test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


open PMix.Window.Mixed

theorem imposed_eq (Q P : ℕ → ℕ) (b n : ℕ) :
    imposed (fun j ↦ plan Y Q P j ≠ none) b n = occupied Q P b n := by
  have he : (fun j ↦ plan Y Q P j ≠ none) = (fun j ↦ ∃ i, On Q P i j) := by
    funext j
    by_cases h : ∃ i, On Q P i j <;> simp [plan,h]
  rw [he]; rfl

theorem thin_iff (Q P : ℕ → ℕ) (a : ℝ) (b n : ℕ) :
    sparse (plan Y Q P) a b n ↔ ((occupied Q P b n).card:ℝ) ≤ a*n := by
  rw [sparse,imposed_eq]

theorem multiply_card {a : ℝ} (ha : 1 ≤ (m:ℝ)*a)
    (h : a*n < ((occupied Q P b n).card:ℝ)) (hm : 0 < m) :
    n < m*(occupied Q P b n).card := by
  have : (n:ℝ) < m*((occupied Q P b n).card:ℝ) := by
    calc
      _ ≤ (m*a)*n := le_mul_of_one_le_left (by positivity) ha
      _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h (by positivity)
  exact_mod_cast this

theorem vol_mono (Q : ℕ → ℕ) : Monotone (volume Q) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    fun _ _ _ ↦ Nat.zero_le _

end Islands

end PMix.Fixed
