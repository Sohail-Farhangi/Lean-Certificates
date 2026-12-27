module
public import Revision.XKPower

/-! The elementary upper-face groups and the exact face-intersection commutator formula. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G I : Type} [Group G] [DecidableEq I]

def mask (A : Finset I) : G →* (Finset I → G) where
  toFun g S := if A ⊆ S then g else 1
  map_one' := by funext; simp
  map_mul' _ _ := by funext i; simp only [Pi.mul_apply]; split <;> simp

theorem mask_value (A S : Finset I) (g : G) :
    mask A g S = if A ⊆ S then g else 1 := rfl

theorem cross (A B : Finset I) (g h : G) :
    bracket (mask A g) (mask B h) = mask (A ∪ B) (bracket g h) := by
  funext i
  simp only [bracket,Pi.mul_apply,Pi.inv_apply,mask_value,Finset.union_subset_iff]
  by_cases ha : A ⊆ i <;> by_cases hb : B ⊆ i <;> simp [ha,hb]

variable [TopologicalSpace G] (S : Tower G)
abbrev Label (I : Type) := ℕ × Finset I

def cubePiece (i : Label I) := (S.N i.1).map (mask i.2)

theorem mask_cont (A : Finset I) : Continuous (mask (G:=G) A) := by
  apply continuous_pi
  intro i
  simp only [mask_value]
  split
  · exact continuous_id
  · exact continuous_const

theorem cubeClosed [CompactSpace G] [T2Space G] (i : Label I) :
    IsClosed (cubePiece S i : Set (Finset I → G)) :=
  ((S.closed _).isCompact.image (mask_cont _)).isClosed


end Katznelson.RightGroup
end
