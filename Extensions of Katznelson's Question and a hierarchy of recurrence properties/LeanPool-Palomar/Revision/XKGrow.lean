module
public import Revision.XKClean

/-! One compact subgroup central modulo an already collapsed kernel can be added without losing Hausdorffness. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [Group G] [TopologicalSpace G] [Right G]
    {K B C : Subgroup G} [CompactSpace K]

theorem Clean.grow (h : Clean K B) (hl : C ≤ K) (hc : IsClosed (C : Set G))
    (hx : ∀ x ∈ C, ∀ y ∈ K, bracket x y ∈ B) : Clean K (C ⊔ B) := by
  have := h.haus
  have := h.normal
  let A := C.subgroupOf K
  let H := B.subgroupOf K
  let f := QuotientGroup.mk' H
  have hf : Continuous f := QuotientGroup.continuous_mk
  have ha : IsClosed (A : Set K) := hc.preimage continuous_subtype_val
  have hs : A ⊔ H = (A.map f).comap f := by
    rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk']
  have hclosed : IsClosed ((A ⊔ H : Subgroup K) : Set K) := by
    rw [hs]
    exact (ha.isCompact.image hf).isClosed.preimage hf
  have hh : ∀ a ∈ A ⊔ H, ∀ b : K, Commute (f a) (f b) := by
    intro a ha b
    rw [hs] at ha
    obtain ⟨x,hx',he⟩ := ha
    rw [← he]
    have he' : bracket x b ∈ H := hx x.val hx' _ b.property
    have hz : bracket x b ∈ f.ker := by rwa [QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker,bracket,map_mul,map_mul,map_mul,map_inv,map_inv,
      mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at hz
    exact hz
  refine ⟨sup_le hl h.le,?_,?_⟩
  · rw [Subgroup.subgroupOf_sup hl h.le]
    apply conjugates
    intro a ha b
    have he := hh a ha b
    apply Subgroup.mem_sup_right
    change bracket a b ∈ H
    rw [← QuotientGroup.ker_mk' H,MonoidHom.mem_ker,bracket,map_mul,map_mul,map_mul,
      map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]
    exact he
  rw [Subgroup.subgroupOf_sup hl h.le]
  exact RightGroup.haus _ hclosed f hf QuotientGroup.mk_surjective
    (by rw [QuotientGroup.ker_mk']; exact le_sup_right) hh


end Katznelson.RightGroup
end
