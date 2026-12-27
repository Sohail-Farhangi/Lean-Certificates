module
public import Revision.UBox

/-! A shared positive set may be transported into several prescribed base sets, with independent restrictions on the multipliers. -/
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

include α in
theorem align {I : Type} (B : I → Set Z.Y) (hB : ∀ i, Z.Pos (B i))
    (U : I → Set K) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)
    (F : Finset I) :
    ∃ D, Z.Pos D ∧ ∀ i ∈ F, ∃ j : ℤ, ∀ z ∈ D, Z.R j z ∈ B i ∧ α.C j z ∈ U i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Set.univ,⟨MeasurableSet.univ,by simp⟩,by simp⟩
  | insert i F _ ih =>
    obtain ⟨D,hd,h⟩ := ih
    obtain ⟨j,E,he,hh⟩ := α.rich _ _ hd (hB i) _ (ho i) (hn i)
    refine ⟨E,he,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨j,fun z hz => (hh _ hz).2⟩
    obtain ⟨m,hm⟩ := h k hk
    exact ⟨m,fun z hz => hm z (hh z hz).1⟩

@[simp] theorem clean (t : ℤ) (z : Z.Y) : normalize A (α.sample A t z) = α.sample A t z := by
  funext r
  simp [normalize,sample,zero]

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
