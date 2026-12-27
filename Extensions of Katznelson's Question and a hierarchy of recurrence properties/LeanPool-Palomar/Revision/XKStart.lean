module
public import Revision.XKClean

/-! An ambient layer induces a Hausdorff quotient on every intermediate group containing it. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [Right G]

theorem Tower.base (S : Tower G) (i : ℕ) {K : Subgroup G} [CompactSpace K] (hk : S.N i ≤ K) :
    Clean K (S.N i) := by
  have := S.quotient i
  refine ⟨hk,inferInstance,?_⟩
  let f : K ⧸ (S.N i).subgroupOf K → G ⧸ S.N i :=
    QuotientGroup.map _ _ K.subtype (by intro a ha; exact ha)
  have hc : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have hi : Injective f := by
    intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    intro h
    change (QuotientGroup.mk a.val : G ⧸ S.N i) = QuotientGroup.mk b.val at h
    apply QuotientGroup.eq.mpr
    change a.val⁻¹*b.val ∈ S.N i
    have hh := QuotientGroup.eq.mp h
    exact hh
  exact (IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨hc,hi,hc.isClosedMap⟩).isEmbedding.t2Space


end Katznelson.RightGroup
end
