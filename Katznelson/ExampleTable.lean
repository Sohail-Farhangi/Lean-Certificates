module
public import Katznelson.ExampleWords

/-! The middle column and all three batch counts of the table. Cardinality counts different prefixes, not profiles which extend them. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

def words (P : Set Profile) (m : ℕ) := prefixWord m '' P

theorem finite_words (m n : ℕ) :
    words (finiteProfiles n) m = Set.range (sparse m (min m n)) := by
  ext w
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    by_cases hi : i.val ≤ m
    · exact ⟨⟨i.val,by omega⟩,rfl⟩
    refine ⟨0,?_⟩
    apply funext
    intro j
    simp [sparse,prefixWord,spot,show j.val+1 ≠ i.val by omega]
  rintro ⟨i,rfl⟩
  exact ⟨spot i.val,⟨⟨i.val,by omega⟩,rfl⟩,rfl⟩

theorem limit_words (m : ℕ) : words limitProfiles m = Set.range (sparse m m) := by
  ext w
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    by_cases hi : i ≤ m
    · exact ⟨⟨i,by omega⟩,rfl⟩
    refine ⟨0,?_⟩
    funext j
    simp [sparse,prefixWord,spot,show j.val+1 ≠ i by omega]
  rintro ⟨i,rfl⟩
  exact ⟨spot i.val,⟨i.val,rfl⟩,rfl⟩

theorem all_words (m : ℕ) : words Set.univ m = Set.univ :=
  Set.eq_univ_of_forall fun w => ⟨extend w,Set.mem_univ _,read_extend w⟩

theorem sparse_size {m k : ℕ} (h : k ≤ m) :
    Nat.card (Set.range (sparse m k)) = k+1 := by
  rw [← Nat.card_congr (Equiv.ofInjective (sparse m k) (sparse_inj h)),Nat.card_fin]

theorem table_counts (m n : ℕ) :
    Nat.card (words (finiteProfiles n) m) = 1 + min m n ∧
    Nat.card (words limitProfiles m) = m+1 ∧
    Nat.card (words Set.univ m) = 2^m := by
  rw [finite_words,limit_words,all_words,sparse_size (min_le_left _ _),
    sparse_size le_rfl,Nat.card_congr (Equiv.Set.univ (Word m))]
  simp [Word,Nat.card_eq_fintype_card,add_comm]


def ZeroFill (P : Set Profile) := ∀ m, ∀ w ∈ words P m, extend w ∈ P

theorem finite_fill (n : ℕ) : ZeroFill (finiteProfiles n) := by
  intro m w hw
  obtain ⟨j,rfl⟩ := (finite_words m n ▸ hw : w ∈ Set.range (sparse m (min m n)))
  unfold sparse
  rw [trunc_eq (by omega : j.val ≤ m)]
  exact ⟨⟨j.val,by omega⟩,rfl⟩

theorem limit_fill : ZeroFill limitProfiles := by
  rintro m w ⟨p,⟨i,rfl⟩,rfl⟩
  rw [truncate]
  exact Set.mem_range_self _

theorem all_fill : ZeroFill Set.univ := fun _ _ _ => Set.mem_univ _

end Katznelson.Examples
end
