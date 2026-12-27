module
public import Revision.AHits

/-! The additive form of compact subsemigroup closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open scoped Pointwise
variable {K : Type} [TopologicalSpace K] [AddGroup K] [CompactSpace K] [T2Space K]
  [IsTopologicalAddGroup K]

theorem compact_group_of_add {E : Set K} (hc : IsClosed E) (hn : E.Nonempty)
    (hm : E + E ⊆ E) : 0 ∈ E ∧ ∀ x ∈ E, -x ∈ E := by
  have add : ∀ a ∈ E, ∀ b ∈ E, a+b ∈ E := fun a ha b hb => hm ⟨a,ha,b,hb,rfl⟩
  have h (S : Set K) (hs : S.Nonempty) (hk : IsCompact S)
      (he : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) : 0 ∈ S := by
    obtain ⟨x,hx,hx'⟩ := exists_idempotent_in_compact_add_subsemigroup
      (fun _ => continuous_id.add continuous_const) S hs hk he
    rwa [← add_left_cancel (hx'.trans (add_zero x).symm)]
  refine ⟨h E hn hc.isCompact add,?_⟩
  intro x hx
  have h' := h ((· + x) '' E) (hn.image _) (hc.isCompact.image
      (continuous_id.add continuous_const)) (by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,add _ (add _ ha _ hx) _ hb,add_assoc _ _ _⟩)
  obtain ⟨a,ha,he⟩ := h'
  rwa [← eq_neg_of_add_eq_zero_left he]

end Katznelson.Lifting.Averaging
end
