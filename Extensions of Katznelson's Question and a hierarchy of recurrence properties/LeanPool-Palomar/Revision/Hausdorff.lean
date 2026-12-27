module
public import Revision.Touch

/-! Passage to the Hausdorff quotient without assuming joint multiplication. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
instance hausdorff : T2Space (G ⧸ kernel G) := by
  rw [t2Space_iff]
  intro a b hn
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
  have h := mt (eq_iff_touch x y).mpr hn
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ : ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ¬(U ∩ V).Nonempty := by
    by_contra! hh
    exact h hh
  let f := QuotientGroup.mk' (kernel G)
  refine ⟨f '' U, f '' V, QuotientGroup.isOpenMap_coe U hu,
    QuotientGroup.isOpenMap_coe V hv, ⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  exact hd ((eq_iff_touch s t).mp he.symm U V hu hv hs ht)

instance quotientSemi : SeparatelyContinuousMul (G ⧸ kernel G) := by
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    rw [(QuotientGroup.isQuotientMap_mk (kernel G)).continuous_iff]
    exact QuotientGroup.continuous_mk.comp (continuous_const_mul x)
  intro a
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
  rw [(QuotientGroup.isQuotientMap_mk (kernel G)).continuous_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_mul_const x)

instance quotientInv [ContinuousInv G] : ContinuousInv (G ⧸ kernel G) := by
  constructor
  rw [(QuotientGroup.isQuotientMap_mk (kernel G)).continuous_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_inv (G:=G))

end Katznelson.Hull
end
