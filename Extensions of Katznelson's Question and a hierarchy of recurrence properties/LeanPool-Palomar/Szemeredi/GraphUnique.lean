module
public import Szemeredi.GraphAgree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Uniqueness on downward closed regions of a countable hierarchy -/
open Seeds MeasurableSpace

namespace Agree
variable {J Ω : Type} {M : J → MeasurableSpace Ω}

theorem region_mono {S T : Set J} (h : S ⊆ T) :
    localField M S ≤ localField M T :=
  iSup_le fun _ => iSup_le fun hi => le_localField M (h hi)

theorem region_insert (M : J → MeasurableSpace Ω) (S : Set J) (i : J) :
    localField M (insert i S) = M i ⊔ localField M S := by
  refine le_antisymm (iSup_le fun j => iSup_le fun hj => ?_)
    (sup_le (le_localField M (mem_insert _ _)) (region_mono (subset_insert _ _)))
  rcases hj with rfl|hj
  · exact le_sup_left
  · exact (le_localField M hj).trans le_sup_right

variable [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem all_finite (hm : ∀ i, M i ≤ m) {S : Set J}
    (h : ∀ t : Finset J, (t : Set J) ⊆ S → Agree μ ν (localField M (t : Set J))) :
    Agree μ ν (localField M S) := by
  classical
  let C := {A : Set Ω | ∃ t : Finset J, (t : Set J) ⊆ S ∧ MeasurableSet[localField M (t : Set J)] A}
  have he : localField M S = generateFrom C := by
    refine le_antisymm (iSup_le fun i => iSup_le fun hi => ?_) (generateFrom_le ?_)
    · intro A hA
      exact measurableSet_generateFrom ⟨{i},by simpa using hi,
        le_localField M (show i ∈ (↑({i} : Finset J) : Set J) by simp) A hA⟩
    · rintro A ⟨t,ht,hA⟩
      exact region_mono ht _ hA
  have hc : IsPiSystem C := by
    rintro _ ⟨s,hs,hA⟩ _ ⟨t,ht,hB⟩ _
    refine ⟨s ∪ t,by rw [Finset.coe_union]; exact union_subset hs ht,?_⟩
    rw [Finset.coe_union]
    exact (region_mono (M := M) subset_union_left _ hA).inter
      (region_mono (M := M) subset_union_right _ hB)
  refine gen (localField_le _ hm _) he hc ?_
  rintro A ⟨t,ht,hA⟩
  exact h t ht _ hA

variable [PartialOrder J] {S U : Set J}

def Down (S : Set J) : Prop := ∀ ⦃i j⦄, i ≤ j → j ∈ S → i ∈ S

structure Compatible (μ ν : Measure Ω) (M : J → MeasurableSpace Ω) (U S : Set J) : Prop where
  le : ∀ i, M i ≤ m
  base : Agree μ ν (localField M U)
  down : Down U
  first : ∀ i ∈ S, i ∉ U → RelativeTo μ (M i) (previous M i) (lower M i)
  second : ∀ i ∈ S, i ∉ U → RelativeTo ν (M i) (previous M i) (lower M i)
  small : ∀ i ∈ S, i ∉ U → Agree μ ν (M i ⊔ lower M i)

theorem Compatible.finite (H : Compatible μ ν M U S) (t : Finset J)
    (ht : (t : Set J) ⊆ S) (hd : Down (t : Set J)) :
    Agree μ ν (localField M (U ∪ (t : Set J))) := by
  classical
  induction t using Finset.eraseInduction with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|hne
    · simpa using H.base
    obtain ⟨i,hi,hmax⟩ := t.exists_maximal hne
    have hk : (↑(t.erase i) : Set J) ⊆ S := fun _ hx => ht (Finset.mem_of_mem_erase hx)
    have hd' : Down (↑(t.erase i) : Set J) := by
      intro j k hjk h
      obtain ⟨hki,hkt⟩ := Finset.mem_erase.mp h
      refine Finset.mem_erase.mpr ⟨?_,hd hjk hkt⟩
      rintro rfl
      exact hki (le_antisymm (hmax hkt hjk) hjk)
    have hrest := ih i hi hk hd'
    let T := U ∪ (↑(t.erase i) : Set J)
    have he : U ∪ (t : Set J) = insert i T := by
      ext j
      by_cases hj : j = i <;> simp [T,hj,hi]
    rw [he]
    by_cases hiu : i ∈ U
    · rw [insert_eq_of_mem (show i ∈ T from Or.inl hiu)]
      exact hrest
    rw [region_insert]
    have hsub : T ⊆ away i := by
      rintro j (hj|hj) hij
      · exact hiu (H.down hij hj)
      · obtain ⟨hji,hjt⟩ := Finset.mem_erase.mp hj
        exact hji (le_antisymm (hmax hjt hij) hij)
    have hp : Iio i ⊆ T := fun j hj =>
      Or.inr (Finset.mem_erase.mpr ⟨(show j < i from hj).ne,hd (le_of_lt hj) hi⟩)
    exact join (H.le i) (localField_le _ H.le T) (region_mono hp)
      (H.small _ (ht hi) hiu) hrest
      ((H.first _ (ht hi) hiu).shrink (H.le i) (localField_le _ H.le _) (region_mono hsub)
        (region_mono hp))
      ((H.second _ (ht hi) hiu).shrink (H.le i) (localField_le _ H.le _) (region_mono hsub)
        (region_mono hp))

theorem Compatible.agree (H : Compatible μ ν M U S)
    (hfin : ∀ i : J, (Iic i).Finite) (hd : Down S) :
    Agree μ ν (localField M S) := by
  apply all_finite H.le
  intro t ht
  have hf : (⋃ i ∈ (t : Set J), Iic i).Finite :=
    (Finset.finite_toSet t).biUnion fun i _ => hfin i
  apply (H.finite hf.toFinset ?_ ?_).mono
  · apply region_mono
    intro i hi
    exact Or.inr (hf.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i,hi,le_rfl⟩))
  · rw [hf.coe_toFinset]
    exact iUnion₂_subset fun _ hi _ hj => hd hj (ht hi)
  · rw [hf.coe_toFinset]
    intro j k hjk hk
    obtain ⟨i,hi,hki⟩ := mem_iUnion₂.mp hk
    exact mem_iUnion₂.mpr ⟨i,hi,hjk.trans hki⟩

end Agree
end Szemeredi.Graph
