module
public import Revision.XKIndices

/-! The generated face group is closed, without taking an additional topological closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

theorem on_piece {F : Finset I} {k : ℕ} {A : Finset I} {a : G}
    (h : a ∈ S.N k) (hf : F ⊆ A) (hc : A.card ≤ 2^k * r) :
    mask A a ∈ cube S r F := by
  by_cases he : k < S.d
  · exact inside_deck (cubePiece S) ((index_mem S r F (k,A)).mpr ⟨he,hf,hc⟩) ⟨a,h,rfl⟩
  rw [S.ended (le_of_not_gt he),Subgroup.mem_bot] at h
  simp [h]

theorem cross_weight {F F' : Finset I} {i j : Label I}
    (hi : i ∈ indices S r F) (hj : j ∈ indices S r F')
    {a b} (ha : a ∈ cubePiece S i) (hb : b ∈ cubePiece S j) :
    bracket a b ∈ deck (cubePiece S) ((indices S r (F ∪ F')).filter fun l => i.1 < l.1) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  rw [cross]
  have hxy := weight_bracket S hx hy
  by_cases he : max i.1 j.1 + 1 < S.d
  · obtain ⟨_,ha,ha'⟩ := (index_mem S r F i).mp hi
    obtain ⟨_,hb,hb'⟩ := (index_mem S r F' j).mp hj
    let l : Label I := (max i.1 j.1 + 1,i.2 ∪ j.2)
    have hl := (index_mem S r (F ∪ F') l).mpr ⟨he,Finset.union_subset_union ha hb,weight r ha' hb'⟩
    exact inside_deck (cubePiece S) (Finset.mem_filter.mpr ⟨hl,
      Nat.lt_succ_of_le (le_max_left _ _)⟩) ⟨_,hxy,rfl⟩
  rw [S.ended (le_of_not_gt he),Subgroup.mem_bot] at hxy
  simp [hxy]

theorem cube_closed [CompactSpace G] [T2Space G] [Right G] (F : Finset I) :
    IsClosed (cube S r F : Set (Finset I → G)) := by
  refine closed_generated (S.power _) _ _ Prod.fst (fun i _ => cubeClosed S i) ?_
  intro i hi j hj a ha b hb
  simpa using cross_weight S r hi hj ha hb


end Katznelson.RightGroup
end
