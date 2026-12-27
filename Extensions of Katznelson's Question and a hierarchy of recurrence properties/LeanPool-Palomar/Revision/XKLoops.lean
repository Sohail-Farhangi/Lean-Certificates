module
public import Revision.XESaturation
public import Revision.XKCore
public import Revision.JRun

/-! The kernel of an invariant equivalence on the whole phase space, as opposed to a single stabilizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

instance : Right (E T) := ⟨Hull.right T⟩
variable (A : Kin T)

def invisible : Subgroup (E T) := ⨅ x : X, A.loops x

theorem invisible_iff (p : E T) :
    p ∈ invisible A ↔ ∀ x, A.r x (p.val x) := Subgroup.mem_iInf

instance : (invisible A).Normal where
  conj_mem p hp q := by
    rw [invisible_iff]
    intro x
    have h := A.passes q ((invisible_iff A p).mp hp ((q⁻¹).val x))
    change A.r ((q*q⁻¹).val x) ((q*(p*q⁻¹)).val x) at h
    rwa [mul_inv_cancel,←mul_assoc] at h

abbrev Seen := E T ⧸ invisible A

theorem seen_eq (p q : E T) :
    (QuotientGroup.mk p : Seen A) = QuotientGroup.mk q ↔
      ∀ x : X, A.send (p.val x) = A.send (q.val x) := by
  rw [QuotientGroup.eq, invisible, Subgroup.mem_iInf]
  exact forall_congr' fun x => (A.loop_iff x p q).trans (A.same _ _).symm


end Katznelson.RightGroup
end
