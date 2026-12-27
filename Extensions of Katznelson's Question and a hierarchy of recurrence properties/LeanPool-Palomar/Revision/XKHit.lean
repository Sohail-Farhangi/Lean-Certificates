module
public import Revision.XKStar
public import Revision.XKBlocks

/-! For each admissible block, the return times to each identity neighborhood meet every finite-sums system. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [Right G]
    (S : Tower G) (r m : ℕ)

theorem recurrent_block (hs : 2^S.d*r < m) {U : Set G} (hu : IsOpen U) (he : 1 ∈ U)
    {f : ℤ → G} (hf : Block S r m f) : DenseFS (fun k => f k ∈ U) := by
  classical
  have h (g : ↥(Uᶜ)) : ∃ V : Set G, IsOpen V ∧ g.val ∈ V ∧ DenseFS (fun k => f k ∉ V) := by
    obtain ⟨V,ho,hg,hv⟩ := diagonal S r (I := Fin m) (by simpa using hs) g.val
      (fun h => g.property (h.symm ▸ he))
    refine ⟨V,ho,hg,fun a => ?_⟩
    by_contra! hn
    let b : Fin m → ℤ := fun i => a.get i.val
    exact hv _ (hf.2 b) (by rw [top_gap,hf.1]) fun A hA => hn _ (gap_mem a hA)
  choose V ho hv hd using h
  obtain ⟨D,hD⟩ := hu.isClosed_compl.isCompact.elim_finite_subcover V ho fun g hg =>
    Set.mem_iUnion.mpr ⟨⟨g,hg⟩,hv _⟩
  intro a
  obtain ⟨n,hn,h'⟩ := DenseFS.finite D (fun g k => f k ∉ V g) (fun i _ => hd i) a
  refine ⟨_,hn,Classical.byContradiction fun hbad => ?_⟩
  obtain ⟨g,hg,hm⟩ := Set.mem_iUnion₂.mp (hD hbad)
  exact h' g hg hm


end Katznelson.RightGroup
end
