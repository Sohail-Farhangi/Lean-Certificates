module
public import Witness.Tails
@[expose] public section
noncomputable section
namespace Witness
open Finset

def badTree (h : ℕ) (H : ℝ) := (range (h+1)).biUnion fun d => badLevel h d H

theorem geom_tree (n : ℕ) :
    (∑ d ∈ range n, (3*(1/4 : ℝ)^d)) = 4*(1-(1/4 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem tree_count (h : ℕ) {H : ℝ} (hH : 0 < H) :
    ((badTree h H).card : ℝ) * H^4 ≤ 4 * mass (Cell h) := by
  have c : (badTree h H).card ≤ ∑ d ∈ range (h+1), (badLevel h d H).card :=
    card_biUnion_le
  calc
    _ ≤ (↑(∑ d ∈ range (h+1), (badLevel h d H).card) : ℝ) * H^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
    _ = ∑ d ∈ range (h+1), ((badLevel h d H).card : ℝ) * H^4 := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ d ∈ range (h+1), 3*(1/4 : ℝ)^d * mass (Cell h) :=
      sum_le_sum fun d hd => level_count (Nat.le_of_lt_succ (mem_range.mp hd)) hH
    _ ≤ _ := by
      rw [← sum_mul,geom_tree]
      apply mul_le_mul_of_nonneg_right _ (by unfold mass; positivity)
      have : (0 : ℝ) ≤ (1/4 : ℝ)^(h+1) := by positivity
      linarith

def Balanced (H : ℝ) {h : ℕ} (x : Word h) : Prop :=
  ∀ d ≤ h, ∀ i : Cell d, |score (fibre h i) x| ≤ H * root h * price d

theorem balanced_of_good {h : ℕ} {H : ℝ} {x : Word h} (hx : x ∉ badTree h H) :
    Balanced H x := by
  intro d hd i
  by_contra! hh
  exact hx (mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),
    mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩)
end Witness
