module
public import Revision.XAGap

/-! Closed periods of an arbitrary compact image and the quotient with all periods removed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {B : Type} [AddCommGroup B]

def periods (S : Set B) : AddSubgroup B where
  carrier := {c | ∀ x ∈ S, x+c ∈ S ∧ x-c ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    exact ⟨by rw [← add_assoc]; exact (hb _ (ha x hx).1).1,
      by rw [← sub_sub]; exact (hb _ (ha x hx).2).2⟩
  neg_mem' := by
    intro a ha x hx
    simpa [sub_eq_add_neg] using (ha x hx).symm

variable [TopologicalSpace B] [IsTopologicalAddGroup B]
theorem periods_closed {S : Set B} (hs : IsClosed S) :
    IsClosed (periods S : Set B) := by
  change IsClosed {c : B | ∀ x ∈ S, x+c ∈ S ∧ x-c ∈ S}
  simp only [Set.ofPred_forall,Set.ofPred_and]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  · exact hs.preimage (show Continuous (fun c => x+c) by fun_prop)
  · exact hs.preimage (show Continuous (fun c => x-c) by fun_prop)


end Katznelson.Additive
end
