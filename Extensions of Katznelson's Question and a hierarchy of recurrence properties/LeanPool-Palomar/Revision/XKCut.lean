module
public import Revision.XKMask

/-! Coordinate erasure acts diagonally on upper faces. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

def cut (j : I) : (Finset I → G) →* (Finset I → G) where
  toFun f A := f (A.erase j)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype I] [TopologicalSpace G] in
theorem cut_of_mem (j : I) (A : Finset I) (a : G) (h : j ∈ A) : cut j (mask A a) = 1 := by
  funext U
  change (if A ⊆ U.erase j then a else 1) = 1
  exact ite_eq_right (fun he : A ⊆ U.erase j => Finset.notMem_erase _ _ (he h))

omit [Fintype I] [TopologicalSpace G] in
theorem cut_of_notMem (j : I) (A : Finset I) (a : G) (h : j ∉ A) :
    cut j (mask A a) = mask A a := by
  funext U
  change mask A a (U.erase j) = mask A a U
  rw [mask_value,mask_value]
  have : A ⊆ U.erase j ↔ A ⊆ U := ⟨fun he => he.trans (Finset.erase_subset _ _),
    fun he _ hi => Finset.mem_erase.mpr ⟨by rintro rfl; exact h hi,he hi⟩⟩
  simp only [this]


end Katznelson.RightGroup
end
