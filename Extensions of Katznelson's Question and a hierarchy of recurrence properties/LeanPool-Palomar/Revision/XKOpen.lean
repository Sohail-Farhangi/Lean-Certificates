module
public import Revision.XKCore

/-! A subgroup quotient is open, by right translation of open sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G] [Right G]

theorem quotient_open (H : Subgroup G) :
    IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ H) := by
  refine .of_isOpenMap_isQuotientMap ?_ (QuotientGroup.isQuotientMap_mk _)
  intro U hu
  let q : G → G ⧸ H := QuotientGroup.mk
  rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
  have hs : q ⁻¹' (q '' U) = ⋃ a : H, (fun g => g*a.val) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨_,QuotientGroup.eq.mp h.symm⟩,by simpa using hy⟩
    rintro ⟨a,ha⟩
    exact ⟨_,ha,(QuotientGroup.eq.mpr (by simp)).symm⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [hs]
  exact isOpen_iUnion fun a => hu.preimage (Right.shift _)


end Katznelson.RightGroup
end
