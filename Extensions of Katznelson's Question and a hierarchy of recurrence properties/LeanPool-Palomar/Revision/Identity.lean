module
public import Revision.Echo
public import Revision.Collapse

/-! The identity lies in every nonempty closed set satisfying the Bohr echo test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [hd : Fact (Drive.Distal T)]

theorem id_mem {C : Set (E T)} (hc : IsClosed C) (hn : C.Nonempty) (he : Echo C) :
    1 ∈ C := by
  obtain ⟨L,hm,hL⟩ := choose_smallest hc hn
  have : CompactSpace L := isCompact_iff_compactSpace.mp hm.1.isCompact
  have : CompactSpace (shadow L) := by
    constructor
    rw [← (proj_surj L).range_eq]
    exact isCompact_range (proj_cont L)
  let f := (QuotientGroup.mk' (kernel (shadow L))).comp (project L)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (proj_cont L)
  have hl := hL _ (mapped hc he hm f hf) (Subgroup.map_subtype_le f.ker)
  have ht : ∀ x : shadow L, Touch 1 x := by
    intro x
    obtain ⟨y,rfl⟩ := proj_surj _ x
    obtain ⟨z,hz,hh⟩ := Subgroup.mem_map.mp (hl y.property)
    have : z = y := Subtype.ext hh
    subst z
    exact (QuotientGroup.eq_one_iff (project L y)).mp hz
  obtain ⟨p,hp,hp'⟩ := hm.2
  rwa [← collapse ht ⟨p,hp'⟩]

end Katznelson.Hull
end
