module

public import PMix.Event

/-! # Exact Hilbert space sum for a finite disjoint union -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace PMix.Motion

theorem event_union {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) : event (S ∪ T) = event S + event T := by
  rw [event,event,event,dite_eq_left (hs.union ht),dite_eq_left hs,dite_eq_left ht]
  exact indicatorConstLp_disjoint_union hs ht _ _ hd _

theorem event_sum {A : Type*} (s : Finset A) (E : A → Set ℝ)
    (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    event (⋃ i ∈ s, E i) = ∑ i ∈ s, event (E i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Finset.sum_empty]
    apply norm_eq_zero.mp
    have h := event_energy (S:=∅) MeasurableSet.empty
    rw [measureReal_empty] at h
    exact sq_eq_zero_iff.mp h
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, MeasurableSet (E i) := fun i hi ↦ hm _ (Finset.mem_insert_of_mem hi)
    have he : MeasurableSet (⋃ i ∈ s, E i) := s.measurableSet_biUnion hs
    rw [Finset.set_biUnion_insert,Finset.sum_insert ha,event_union (hm _ (Finset.mem_insert_self a s)) he]
    · rw [ih hs (fun i hi j hj ↦ hd _ (Finset.mem_insert_of_mem hi) _ (Finset.mem_insert_of_mem hj))]
    exact disjoint_iUnion_right.mpr fun j ↦ disjoint_iUnion_right.mpr fun hj ↦
      hd _ (Finset.mem_insert_self a s) _ (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)

end PMix.Motion
