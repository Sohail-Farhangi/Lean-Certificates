module
public import Szemeredi.ArrayFreeze

/-! # Countable closure under parent witnesses -/

@[expose] public section
noncomputable section

open Set

namespace Szemeredi.Seeds

variable {α U : Type*}

/-- The finite choices are the node bit list, the parent bit list, a
rational table on parent patterns and the outside bit list. -/
abbrev SearchRule (α U : Type*) :=
  U → Finset α → (P : Finset α) → ((P → Bool) → ℚ) → Finset α → Finset α

namespace SearchRule

def small (L : Set α) : Set (Finset α) := {K | (K : Set α) ⊆ L}

theorem small_countable {L : Set α} (h : L.Countable) : (small L).Countable := by
  apply (countable_ofPred_finite_subset h).preimage (f := fun K : Finset α => (K : Set α))
    Finset.coe_injective |>.mono
  exact fun K hK => ⟨K.finite_toSet,hK⟩

variable (R : SearchRule α U) (extra : α → Set α)

def step (L : Set α) : Set α :=
  L ∪ (⋃ a ∈ L, extra a) ∪
    ⋃ u, ⋃ A ∈ small L, ⋃ P ∈ small L, ⋃ q, ⋃ D ∈ small L, (R u A P q D : Set α)

theorem le_step (L : Set α) : L ⊆ step R extra L := fun _ h => Or.inl (Or.inl h)

theorem step_countable [Countable U] {L : Set α} (hl : L.Countable)
    (he : ∀ a, (extra a).Countable) : (step R extra L).Countable := by
  have hs := small_countable hl
  exact (hl.union (hl.biUnion fun a _ => he a)).union <| countable_iUnion fun u =>
    hs.biUnion fun A _ => hs.biUnion fun P _ => countable_iUnion fun q =>
      hs.biUnion fun D _ => (R u A P q D).finite_toSet.countable

theorem finite_stage {L : ℕ → Set α} (hl : Monotone L)
    {K : Set α} (hk : K.Finite) (hs : K ⊆ ⋃ n, L n) : ∃ n, K ⊆ L n := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a K _ _ ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hs (mem_insert a _))
    obtain ⟨m,hm⟩ := ih ((subset_insert _ _).trans hs)
    exact ⟨max n m,insert_subset (hl (le_max_left _ _) hn) (hm.trans (hl (le_max_right _ _)))⟩

theorem closure [Countable U] (he : ∀ a, (extra a).Countable)
    {L : Set α} (hl : L.Countable) :
    ∃ F : Set α, L ⊆ F ∧ F.Countable ∧ (∀ a ∈ F, extra a ⊆ F) ∧
      ∀ u (A : Finset α), (A : Set α) ⊆ F → ∀ P : Finset α, (P : Set α) ⊆ F →
      ∀ q (D : Finset α), (D : Set α) ⊆ F → (R u A P q D : Set α) ⊆ F := by
  let C := fun n : ℕ => (step R extra)^[n] L
  have hs : ∀ n, C (n+1) = step R extra (C n) := fun n => Function.iterate_succ_apply' _ _ _
  have hm : Monotone C := monotone_nat_of_le_succ fun n => (hs n).symm ▸ le_step R extra (C n)
  have hc : ∀ n, (C n).Countable := by
    intro n
    induction n with
    | zero => exact hl
    | succ n ih => rw [hs]; exact step_countable R extra ih he
  refine ⟨⋃ n, C n, subset_iUnion C 0, countable_iUnion hc, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    apply mem_iUnion.mpr
    refine ⟨n+1, ?_⟩
    rw [hs]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨a,hn,hb⟩))
  · intro u A ha P hp q D hd
    obtain ⟨n,hn⟩ := finite_stage hm
      ((A.finite_toSet.union P.finite_toSet).union D.finite_toSet)
      (union_subset (union_subset ha hp) hd)
    refine subset_trans ?_ (subset_iUnion C (n+1))
    rw [hs]
    intro b hb
    apply Or.inr
    exact mem_iUnion.mpr ⟨u, mem_iUnion₂.mpr ⟨A, fun _ h => hn (Or.inl (Or.inl h)),
      mem_iUnion₂.mpr ⟨P, fun _ h => hn (Or.inl (Or.inr h)), mem_iUnion.mpr ⟨q,
        mem_iUnion₂.mpr ⟨D, fun _ h => hn (Or.inr h),hb⟩⟩⟩⟩⟩

end SearchRule
end Szemeredi.Seeds
