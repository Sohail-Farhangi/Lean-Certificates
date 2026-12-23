module
public import Witness.Aligned
/-! The endpoint and tail discarded by the pair tests do not
affect the three limiting weights. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Finset Random
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

theorem weight_sum (p : ℕ × ℕ) :
    C.weight p.1 (B.cells 1 p) + C.weight p.1 (B.cells step p) +
      C.weight p.1 (B.cells step⁻¹ p) = 1 := by

  let r := C.radix p.1
  let t := fun i => (B.E p.1).error i p.2
  have hh (i : ℕ) : (if t i = 1 then (1 : ℕ) else 0) + (if t i = step then 1 else 0) +
      (if t i = step⁻¹ then 1 else 0) = 1 := by
    have h : -1 ≤ (t i).toAdd ∧ (t i).toAdd ≤ 1 := (B.E _).error_small _ _
    have hu : t i = 1 ∨ t i = step ∨ t i = step⁻¹ := by
      rcases (show (t i).toAdd = 0 ∨ (t i).toAdd = 1 ∨ (t i).toAdd = -1 by omega)
        with h'|h'|h'
      · exact Or.inl (Multiplicative.toAdd.injective h')
      · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h'))
      · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h'))
    rcases hu with e|e|e <;> rw [e] <;> decide
  have he := sum_congr (s₁ := range r) rfl (fun i _ => hh i)
  simp only [sum_add_distrib,← sum_filter,sum_const,card_range,smul_eq_mul,mul_one] at he
  unfold Clock.weight
  rw [← add_div,← add_div,div_eq_iff (Nat.cast_ne_zero.mpr (C.radix_pos _).ne'),one_mul]
  exact_mod_cast (show (B.cells 1 p).card + (B.cells step p).card +
    (B.cells step⁻¹ p).card = r from he)

theorem fraction {r d : ℕ} (hr : 0 < r) {δ α : ℝ} (hd : (d : ℝ)+1 ≤ α*r)
    {A : Finset ℕ} (ha : A ⊆ range r)
    (he : |((A ∩ indices r d).card : ℝ) - (indices r d).card*(3/16:ℝ)| < 2*δ*r) :
    |(A.card : ℝ)/r - 3/16| < 2*δ + α := by
  have hi : A ∪ indices r d ⊆ range r := union_subset ha (fun _ hu =>
    mem_range.mpr ((mem_Ico.mp hu).2.trans_le (Nat.sub_le _ _)))
  have hl : (↑(indices r d).card : ℝ) ≤ r := by
    exact_mod_cast (show (indices r d).card ≤ r by unfold indices; rw [Nat.card_Ico]; omega)
  have hL : (r : ℝ) ≤ (indices r d).card + (d+1:ℝ) := by
    exact_mod_cast (show r ≤ (indices r d).card + (d+1) by
      unfold indices; rw [Nat.card_Ico]; omega)
  have hm : (↑(A ∩ indices r d).card : ℝ) ≤ A.card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hM : (↑A.card : ℝ) + (indices r d).card ≤ r + (A ∩ indices r d).card := by
    exact_mod_cast (show A.card + (indices r d).card ≤ r + (A ∩ indices r d).card by
      rw [← card_union_add_card_inter]; exact Nat.add_le_add_right
        ((card_le_card hi).trans_eq (card_range _)) _)
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [abs_lt] at he ⊢
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith
end Witness.Tower.Plan
