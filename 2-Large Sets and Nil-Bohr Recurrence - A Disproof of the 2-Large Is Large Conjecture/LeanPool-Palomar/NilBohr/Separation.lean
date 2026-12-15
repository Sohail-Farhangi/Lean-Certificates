module

public import NilBohr.FactorArgument
public import NilBohr.Alweiss
public import NilBohr.Odd
public import NilBohr.NilSystems

/-! # The main implications in Section 4 of arXiv 2610.16605v4

See Paper.lean for the proofs of the hypotheses in these implications. The proof of the separation
uses only the forward part of the return-neighborhood characterization.
-/

@[expose] public section
namespace NilBohr
open ProLimits NilSystems

theorem Theorems.piecewise_iff (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    {S : Set ℕ} (hS : PiecewiseSyndetic S) : TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, twoLarge_of_piecewise h41 hex hc hS⟩

/-- The disproof and the failure of partition regularity use the same set. -/
theorem separation_of_seed {K : SystemClass}
    (h41 : Theorem41 K) (hex : HasMaximalFactors K) (hc : Characteristic K)
    {E : Set ℕ} (hr : NilBohrRecurrent E) (he : ¬ TwoLarge E) :
    TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
    ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  have ht := not_three_large_union he
  exact ⟨twoLarge_of_piecewise h41 hex hc (offThree_syndetic.piecewise.mono
    Set.subset_union_left) (hr.mono Set.subset_union_right), ht,
    fun h => ht (h 3 (by decide)), split_offThree E he⟩

/-- Corollary 4.5, with the external recurrence and structure inputs displayed. -/
theorem Theorems.corollary45 (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    (ha : Alweiss.RecurrenceInput) : ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed ha
  obtain ⟨h, h', _⟩ := separation_of_seed h41 hex hc hr he
  exact ⟨_, h, h'⟩

/-- A partition into two disjoint cells each failing binary largeness. -/
theorem Theorems.not_partition_regular (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    (ha : Alweiss.RecurrenceInput) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed ha
  obtain ⟨h, _, _, hd, hu, hA, hB⟩ := separation_of_seed h41 hex hc hr he
  exact ⟨_, _, hd, hu.symm ▸ h, hA, hB⟩

theorem Theorems.odd_variant (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    {E : Set ℕ} (hr : NilBohrRecurrent E) (he : ¬ TwoLarge E) :
    TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  ⟨twoLarge_of_piecewise h41 hex hc (offTwo_syndetic.piecewise.mono
    Set.subset_union_left) (hr.mono Set.subset_union_right), not_three_large_union_odd he⟩

end NilBohr
