module
public import Katznelson.CutDigits

/-! There are at most |s| starting residues from which a signed shift s crosses a chosen block boundary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def badEnd (d : ℕ) (s : ℤ) (r : ℤ) : Prop := r+s < 0 ∨ (d:ℤ) ≤ r+s

instance (d : ℕ) (s r : ℤ) : Decidable (badEnd d s r) := by unfold badEnd; infer_instance

theorem ends_size (d : ℕ) (s : ℤ) :
    ((Finset.range d).filter (fun i : ℕ => badEnd d s i)).card ≤ s.natAbs := by
  by_cases hs : 0 ≤ s
  · apply le_trans (b:=(Finset.Ico (d-s.natAbs) d).card)
    · apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter,Finset.mem_range] at hi
      unfold badEnd at hi
      rw [Finset.mem_Ico]
      omega
    rw [Nat.card_Ico]
    omega
  apply le_trans (b:=(Finset.range s.natAbs).card)
  · apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter,Finset.mem_range] at hi
    unfold badEnd at hi
    rw [Finset.mem_range]
    omega
  exact Finset.card_range _ |>.le

theorem ends_period (d : ℕ) (s a : ℤ) :
    block d (fun z => if badEnd d s (z%d) then 1 else 0) a ≤ s.natAbs := by
  let f (u : ℤ) : ℝ := if badEnd d s u then 1 else 0
  rw [starts d (fun z => f (z%d)) (by intro x; rw [add_comm,Int.add_emod_right])]
  have he : block d (fun z => f (z%d)) 0 = ∑ i ∈ Finset.range d, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [add_zero]
    exact congrArg f (Int.emod_eq_of_lt (by omega) (by omega))
  rw [he]
  simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ends_size d s

theorem no_carry {d : ℕ} (hd : 0 < d) (s a : ℤ) (h : ¬ badEnd d s (a%d)) :
    (s+a)/(d:ℤ) = a/(d:ℤ) := by
  have he := Int.emod_add_mul_ediv a d
  rw [show s+a = (a%d+s)+d*(a/d) by omega,Int.add_mul_ediv_left _ _ (by omega)]
  unfold badEnd at h
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

variable {V : ℕ → ℕ} {u : ℕ → Stream V}

def ConstantBlock (u : ℕ → Stream V) (d i : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ a b : ℤ, a/(d:ℤ) = b/(d:ℤ) →
    answer i (move V a (u n)) = answer i (move V b (u n))

theorem shift_freq {d i : ℕ} (hd : 0 < d) (h : ConstantBlock u d i) (s : ℤ) :
    Frequency (move V) u {x | answer i (move V s x) ≠ answer i x}
      ((s.natAbs : ℝ≥0∞) / d) := by
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with n hn
  intro a
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_mul_cancel₀ _ (by positivity)]
  apply le_trans _ (ends_period d s a)
  apply Finset.sum_le_sum
  intro i' _
  simp only [← (move V).add,indicator,mem_ofPred_eq]
  split
  · next h =>
    rw [ite_eq_left (show badEnd d s ((i'+a)%d) by
      by_contra e
      apply h
      rw [← (move V).add,← (move V).add,← (move V).add]
      exact hn _ _ (by rw [add_assoc]; exact no_carry hd _ _ e))]
  split <;> norm_num

end Katznelson.Limit
end
