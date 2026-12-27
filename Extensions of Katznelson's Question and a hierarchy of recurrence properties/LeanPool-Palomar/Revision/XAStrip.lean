module
public import Revision.XAPeriods

/-! Removing the entire stabilizer leaves a set with no nonzero periods. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {B : Type} [AddCommGroup B]
def strip (S : Set B) := QuotientAddGroup.mk' (periods S)

theorem saturated {S : Set B} {x : B} (h : strip S x ∈ strip S '' S) : x ∈ S := by
  obtain ⟨y,hy,he⟩ := h
  have ht : y-x ∈ periods S :=
    (QuotientAddGroup.eq_zero_iff _).mp (show strip S (y-x) = 0 by rw [map_sub,he,sub_self])
  simpa using (ht y hy).2

theorem strip_zero (S : Set B) {z : B ⧸ periods S}
    (hz : z ∈ periods (strip S '' S)) : z = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (periods S) z
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  intro y hy
  have h := hz _ (Set.mem_image_of_mem (strip S) hy)
  exact ⟨saturated (by rw [map_add]; exact h.1),saturated (by rw [map_sub]; exact h.2)⟩


end Katznelson.Additive
end
