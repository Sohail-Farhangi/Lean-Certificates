module

public import NilBohr.ComponentsQuotient
public import Mathlib.GroupTheory.Finiteness

/-!
# Finite generation of a uniform lattice in a connected group

Use finitely many relatively compact open sets to cover the quotient.
The return elements between two translates of their union form a finite
generating set, by connectedness upstairs.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Function Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)]

theorem covering_set :
    ∃ K : Set G, IsCompact K ∧ 1 ∈ interior K ∧ ∀ x : G,
      ∃ u ∈ interior K, ∃ a ∈ Γ, u * a = x := by
  choose D hd hh using fun x : G => exists_compact_mem_nhds x
  let P : G → G ⧸ Γ := QuotientGroup.mk
  have hcov : (univ : Set (G ⧸ Γ)) ⊆ ⋃ x : G, P '' interior (D x) := by
    intro y _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hh x),rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => P '' interior (D x))
    (fun _ => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcov
  let K := D 1 ∪ ⋃ x ∈ s, D x
  refine ⟨K,(hd 1).union (s.isCompact_biUnion fun x _ => hd x),
    interior_mono subset_union_left (mem_interior_iff_mem_nhds.mpr (hh 1)),?_⟩
  intro x
  obtain ⟨y,hy,u,hu,he⟩ := mem_iUnion₂.mp (hs (mem_univ (P x)))
  have hi : D y ⊆ K := fun z hz => Or.inr (mem_iUnion₂.mpr ⟨y,hy,hz⟩)
  exact ⟨u,interior_mono hi hu,u⁻¹*x,QuotientGroup.eq.mp he,mul_inv_cancel_left _ _⟩

/-- A discrete cocompact subgroup of a connected locally compact
Hausdorff group is finitely generated. -/
theorem lattice_fg [DiscreteTopology Γ] [T2Space G] [ConnectedSpace G] : Γ.FG := by
  obtain ⟨K,hK,h1,hcov⟩ := covering_set Γ
  let D := (fun p : G × G => p.1⁻¹ * p.2) '' (K ×ˢ K)
  let F := D ∩ (Γ : Set G)
  have hd : IsCompact D := (hK.prod hK).image (continuous_fst.inv.mul continuous_snd)
  have hf : F.Finite := by
    have hi : IsDiscrete (Γ : Set G) := ⟨inferInstanceAs (DiscreteTopology Γ)⟩
    exact (hd.inter_right Subgroup.isClosed_of_discreteTopology).finite (hi.mono inter_subset_right)
  let L := Subgroup.closure F
  let V (a : G) := (fun x => x * a) '' interior K
  have hv (a : G) : IsOpen (V a) := isOpenMap_mul_right a _ isOpen_interior
  let U := ⋃ a ∈ L, V a
  have hle : L ≤ Γ := (Subgroup.closure_le Γ).mpr inter_subset_right
  have hforce {x a : G} (hx : x ∈ U) (ha : a ∈ Γ) (hxa : x ∈ V a) : a ∈ L := by
    obtain ⟨b,hb,v,hv',hvb⟩ := mem_iUnion₂.mp hx
    obtain ⟨u,hu,hua⟩ := hxa
    change v * b = x at hvb
    change u * a = x at hua
    have he : u⁻¹ * v = a * b⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq,mul_assoc,hvb,← hua,inv_mul_cancel_left]
    have hmem : a * b⁻¹ ∈ F :=
      ⟨⟨(u,v),⟨interior_subset hu,interior_subset hv'⟩,he⟩,Γ.mul_mem ha (Γ.inv_mem (hle hb))⟩
    simpa only [inv_mul_cancel_right] using L.mul_mem (Subgroup.subset_closure hmem) hb
  have hcl : IsClopen U := by
    refine ⟨?_,isOpen_biUnion fun a _ => hv a⟩
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨u,hu,a,ha,he⟩ := hcov x
    have hn : a ∉ L := fun h => hx (mem_iUnion₂.mpr ⟨a,h,u,hu,he⟩)
    exact Filter.mem_of_superset ((hv a).mem_nhds ⟨u,hu,he⟩)
      (fun _ hy hh => hn (hforce hh ha hy))
  have he : U = univ := hcl.eq_univ ⟨1,mem_iUnion₂.mpr ⟨1,L.one_mem,1,h1,mul_one _⟩⟩
  refine Γ.fg_iff.mpr ⟨F,le_antisymm hle ?_,hf⟩
  intro a ha
  exact hforce (show a ∈ U by rw [he]; trivial) ha ⟨1,h1,one_mul _⟩

end NilBohr.NilSystems.Components
