module
public import Revision.XAFixed

/-! Realize every point in a translation orbit closure by a single limit operator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [TopologicalSpace B] {u : Transform A B}
    {p q : A → B}
def orbit (p : A → B) : Set (A → B) := closure (Set.range fun a => shift a p)

theorem shift_orbit (a : A) (p : A → B) : shift a p ∈ orbit p := subset_closure ⟨a,rfl⟩

theorem active.mem (hu : active u) (p : A → B) : u p ∈ orbit p := by
  refine closure_minimal (t := {v : Transform A B | v p ∈ orbit p}) ?_
    (isClosed_closure.preimage (continuous_apply p)) hu
  rintro _ ⟨a,rfl⟩
  exact shift_orbit a p

variable [T2Space B] [CompactSpace B]
theorem lift_orbit (h : q ∈ orbit p) : ∃ u, active u ∧ u p = q := by
  refine closure_minimal (t := (fun u : Transform A B => u p) '' {v | active v}) ?_
    (active_closed.isCompact.image (continuous_apply p)).isClosed h
  rintro _ ⟨a,rfl⟩
  exact ⟨_,active_shift a,rfl⟩


end Katznelson.Additive
end
