module
public import Revision.Everywhere

/-! A collapsed subgroup forces simultaneous approximate visits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [RightCont G]
  {L : Subgroup G} [CompactSpace L]

theorem visit_dense (ht : ∀ x : shadow L, Touch 1 x)
    {U : Set G} (hu : IsOpen U) (hn : U.Nonempty) :
    Dense {p : L | ∃ x ∈ U, x * p.val ∈ U} := by
  have ho := (phi_open _ (hu.prod hu)).preimage
    (continuous_subtype_val (p := fun v => v ∈ shadow L))
  refine (shadow_dense ht ho ?_).mono ?_
  swap
  · rintro p ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩
    have he : x⁻¹*y = p.val := tag.injective h
    exact ⟨x,hx,by rwa [← he,mul_inv_cancel_left]⟩
  obtain ⟨a,ha⟩ := hn
  exact ⟨1,(a,a),⟨ha,ha⟩,by simp [φ]⟩

end Katznelson.Hull
end
