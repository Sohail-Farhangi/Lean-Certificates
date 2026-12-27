module
public import Revision.Everywhere

/-! The Hausdorff image of a compact subgroup is a compact topological group: divide before taking the quotient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [RightCont G]
  {L : Subgroup G}
abbrev Torso (L : Subgroup G) := shadow L ⧸ kernel (shadow L)
def core (L : Subgroup G) : L →* Torso L :=
  (QuotientGroup.mk' (kernel (shadow L))).comp (project L)
theorem core_cont (L : Subgroup G) : Continuous (core L) :=
  QuotientGroup.continuous_mk.comp (proj_cont L)
theorem core_surj (L : Subgroup G) : Surjective (core L) :=
  (QuotientGroup.mk_surjective).comp (proj_surj L)
theorem core_compact (L : Subgroup G) [CompactSpace L] : CompactSpace (Torso L) := by
  constructor
  rw [← (core_surj L).range_eq]
  exact isCompact_range (core_cont L)
theorem core_top (L : Subgroup G) [CompactSpace L] : IsTopologicalGroup (Torso L) := by
  have hp : Continuous (fun p : L × L => (core L p.1,core L p.2)) :=
    ((core_cont _).comp continuous_fst).prodMk ((core_cont _).comp continuous_snd)
  have hs : Surjective (fun p : L × L => (core L p.1,core L p.2)) := by
    rintro ⟨a,b⟩
    obtain ⟨u,rfl⟩ := core_surj L a
    obtain ⟨v,rfl⟩ := core_surj L b
    exact ⟨(u,v),rfl⟩
  have hc : Continuous fun p : L × L => project L (p.1⁻¹ * p.2) :=
    (phi_quot.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hd : Continuous fun p : Torso L × Torso L => p.1⁻¹*p.2 := by
    rw [(hp.isClosedMap.isQuotientMap hp hs).continuous_iff]
    refine (QuotientGroup.continuous_mk.comp hc).congr fun p => ?_
    change core L (p.1⁻¹*p.2) = _
    rw [map_mul,map_inv]
    rfl
  refine {continuous_inv := continuous_inv,continuous_mul := ?_}
  simpa only [Function.comp_def,inv_inv] using
    hd.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)

end Katznelson.Hull
end
