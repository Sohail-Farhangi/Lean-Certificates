module
public import Revision.OpenPhi

/-! If the Hausdorff quotient collapses, every coarser open patch is dense in the original subgroup topology. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [RightCont G]
  {L : Subgroup G}

theorem finite_many (ht : ∀ x : shadow L, Touch 1 x)
    {U : Set (shadow L)} (hu : IsOpen U) (hn : U.Nonempty) (s : Finset L) :
    ∃ x : shadow L, ∀ g ∈ s, x * project L g ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a s _ ih =>
    let V := ⋂ g ∈ s, (· * project L g) ⁻¹' U
    have ho : IsOpen V := isOpen_biInter_finset fun g _ => hu.preimage (continuous_mul_const _)
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hn
    have hb := (ht x).symm.trans (ht (y * (project L a)⁻¹))
    obtain ⟨z,hz,hz'⟩ := hb _ _ ho (hu.preimage (continuous_mul_const (project L a)))
      (Set.mem_iInter₂.mpr hx) (by rwa [Set.mem_preimage,inv_mul_cancel_right])
    refine ⟨z,fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl|hh
    · exact hz'
    exact Set.mem_iInter₂.mp hz g hh

theorem shadow_dense [CompactSpace L] (ht : ∀ x : shadow L, Touch 1 x)
    {U : Set (shadow L)} (hu : IsOpen U) (hn : U.Nonempty) :
    Dense (project L ⁻¹' U) := by
  intro x
  rw [mem_closure_iff]
  intro V hv hx
  have ho (a : L) : IsOpen ((· * a) ⁻¹' V) :=
    hv.preimage (((RightCont.cont a.val).comp continuous_subtype_val).subtype_mk _)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ ho (by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y⁻¹*x,by rwa [Set.mem_preimage,mul_inv_cancel_left]⟩)
  obtain ⟨z,hz⟩ := finite_many ht hu hn s
  obtain ⟨y,rfl⟩ := proj_surj _ z
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hg,hv⟩ := Set.mem_iUnion.mp hg
  exact ⟨y*g,hv,by rw [Set.mem_preimage,map_mul]; exact hz _ hg⟩

end Katznelson.Hull
end
