module
public import Revision.XAActive

/-! A principal left ideal in the shift enveloping semigroup contains an idempotent. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [TopologicalSpace B] [CompactSpace B] [T2Space B]

theorem get_idempotent {u : Transform A B} (hu : active u) :
    ∃ v : Transform A B, active v ∧ (v ∘ u) ∘ (v ∘ u) = v ∘ u := by
  let : Mul (Transform A B) := ⟨fun x y => x ∘ y⟩
  let : Semigroup (Transform A B) := ⟨fun _ _ _ => rfl⟩
  have hr (v : Transform A B) : Continuous (fun r => r*v) :=
    continuous_pi fun a => continuous_apply (v a)
  let J := (fun v => v*u) '' {v : Transform A B | active v}
  have hc : IsCompact J := active_closed.isCompact.image (hr u)
  have hn : J.Nonempty := ⟨u*u, u,hu,rfl⟩
  have hm : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*u*y, active.comp (active.comp hx hu) hy, mul_assoc ..⟩
  obtain ⟨e,⟨v,hv,rfl⟩,he⟩ := exists_idempotent_in_compact_subsemigroup hr J hn hc hm
  exact ⟨v,hv,he⟩


end Katznelson.Additive
end
