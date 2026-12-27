module
public import Revision.UCocycle

/-! The second return starts and ends in the first success set, so that all intermediate multipliers are controlled. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

theorem two {B : Set Z.Y} {F H : Set A.Row} {U V W : Set (Array A K)}
    (g : ∀ z w : Array A K, (∀ i ∈ H, ∃ a ∈ V, z i = a i) → w ∈ W → z*w ∈ U)
    {t s : ℤ} (he : ∀ r, A.time r (t+s) = A.time r t + A.time (A.move t r) s)
    {D : Set Z.Y} (ht : ∀ z ∈ D, z ∈ B ∧ (∀ a ∈ F, Z.R (A.time a t) z ∈ B) ∧ α.sample A t z ∈ V)
    (hs : α.Result A D (A.move t '' (F ∪ H)) s (twist A t ⁻¹' W)) :
    α.Result A B F (t+s) U := by
  obtain ⟨E,he',hg⟩ := hs
  refine ⟨E,he',fun z hz => ?_⟩
  obtain ⟨hz',h,h'⟩ := hg z hz
  let y (r) := Z.R (A.time (A.move t r) s) z
  have hh (r) (hr : r ∈ F ∪ H) : y r ∈ D := h _ (Set.mem_image_of_mem _ hr)
  refine ⟨(ht _ hz').1,fun a ha => ?_,?_⟩
  · rw [he,Z.add]
    exact (ht _ (hh a (.inl ha))).2.1 a ha
  have eq : α.sample A (t+s) z =
      (fun i => α.sample A t (y i) i) * twist A t (α.sample A s z) := by
    funext i
    simp only [sample,he,α.add,Pi.mul_apply,twist,y]
  rw [eq]
  exact g _ _ (fun i hi => ⟨_,(ht _ (hh i (.inr hi))).2.2,rfl⟩) h'

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
