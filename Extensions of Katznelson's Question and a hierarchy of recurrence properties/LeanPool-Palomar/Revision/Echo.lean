module
public import Revision.SemiBohr
public import Revision.Smallest

/-! Every continuous homomorphism of a meeting subgroup still meets on the kernel. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {C : Set G}

def Echo (C : Set G) := ∀ a ∈ C, ∀ D : Set G, IsClosed D → Disjoint C D →
  Bohr {n : ℕ | a^n ∉ D}

theorem mapped {L : Subgroup G} [CompactSpace L]
    {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [SeparatelyContinuousMul H] [ContinuousInv H]
    (hc : IsClosed C) (he : Echo C) (hm : meets C L)
    (f : L →* H) (hf : Continuous f) : meets C (f.ker.map L.subtype) := by
  have hk : IsClosed (f.ker : Set L) := isClosed_eq hf continuous_const
  refine ⟨(hk.isCompact.image continuous_subtype_val).isClosed,?_⟩
  obtain ⟨a,ha,hl⟩ := hm.2
  let U := (f '' (Subtype.val ⁻¹' C : Set L))ᶜ
  have hu : IsOpen U :=
    ((hc.preimage continuous_subtype_val).isCompact.image hf).isClosed.isOpen_compl
  by_contra hn
  have hh : 1 ∈ U := by
    rintro ⟨x,hx,h⟩
    exact hn ⟨x.val,hx,x,h,rfl⟩
  obtain ⟨V,hv,hv1,hd,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hu
    (Set.singleton_subset_iff.mpr hh)
  let B := Subtype.val '' (f ⁻¹' closure V)
  have hB : IsClosed B :=
    ((isClosed_closure.preimage hf).isCompact.image continuous_subtype_val).isClosed
  have hs : Disjoint C B := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    exact hd hy ⟨y,hx,rfl⟩
  obtain ⟨n,hn',_,hn''⟩ := hits (f ⟨a,hl⟩) (he a ha B hB hs) hv (hv1 (Set.mem_singleton 1))
  apply hn'
  refine ⟨(⟨a,hl⟩:L)^n,?_,Subgroup.coe_pow _ _ _⟩
  rw [Set.mem_preimage,map_pow]
  exact subset_closure hn''

end Katznelson.Hull
end
