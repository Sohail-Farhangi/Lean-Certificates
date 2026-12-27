module
public import Revision.UFund

/-! A nonempty compact multiplication-closed set in a Hausdorff group is a subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
variable {K : Type} [TopologicalSpace K] [Group K] [CompactSpace K] [T2Space K]
  [IsTopologicalGroup K]

theorem compact_group_of_mul {E : Set K} (hc : IsClosed E) (hn : E.Nonempty)
    (hm : E * E ⊆ E) : 1 ∈ E ∧ ∀ x ∈ E, x⁻¹ ∈ E := by
  have mul : ∀ a ∈ E, ∀ b ∈ E, a*b ∈ E := fun a ha b hb => hm ⟨a,ha,b,hb,rfl⟩
  have h (S : Set K) (hs : S.Nonempty) (hk : IsCompact S)
      (he : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) : 1 ∈ S := by
    obtain ⟨x,hx,hx'⟩ := exists_idempotent_in_compact_subsemigroup
      (fun _ => continuous_id.mul continuous_const) S hs hk he
    rwa [← mul_left_cancel (hx'.trans (mul_one x).symm)]
  refine ⟨h E hn hc.isCompact mul,?_⟩
  intro x hx
  have h' := h ((· * x) '' E) (hn.image _) (hc.isCompact.image
      (continuous_id.mul continuous_const)) (by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,mul _ (mul _ ha _ hx) _ hb,mul_assoc _ _ _⟩)
  obtain ⟨a,ha,he⟩ := h'
  rwa [← eq_inv_of_mul_eq_one_left he]

end RegisterAction

end Katznelson.Lifting
end
