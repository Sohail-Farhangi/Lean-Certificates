module
public import Revision.XAClosed

/-! Composition-closed pointwise limits of translations of configurations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [TopologicalSpace B]
abbrev Transform (A B : Type) := (A → B) → A → B
def active (u : Transform A B) : Prop :=
  u ∈ closure (Set.range (fun a : A => (shift a : Transform A B)))

theorem active_shift (a : A) : active (shift a : Transform A B) :=
  subset_closure ⟨a,rfl⟩

theorem active_closed : IsClosed {u : Transform A B | active u} := isClosed_closure

theorem active.comp {u v : Transform A B} (hu : active u) (hv : active v) :
    active (u ∘ v) := by
  have hr (p : Transform A B) : Continuous (fun r : Transform A B => r ∘ p) :=
    continuous_pi fun _ => continuous_apply _
  refine closure_minimal (t := {r : Transform A B | active (r ∘ v)})
    ?_ (active_closed.preimage (hr v)) hu
  rintro _ ⟨a,rfl⟩
  have hl : Continuous (fun r : Transform A B => shift a ∘ r) :=
    continuous_pi fun p => (shift_cont a).comp (continuous_apply p)
  refine closure_minimal (t := {r : Transform A B | active (shift a ∘ r)})
    ?_ (active_closed.preimage hl) hv
  rintro _ ⟨b,rfl⟩
  change active (shift a ∘ shift b : Transform A B)
  rw [show (shift a ∘ shift b : Transform A B) = shift (a+b) from funext (shift_shift a b)]
  exact active_shift _


end Katznelson.Additive
end
