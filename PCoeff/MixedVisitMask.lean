module

public import PCoeff.MixedMasks

/-! # A bad phase window is covered by its sparse checkpoint masks -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Matrix Classical
namespace PMix.Window.Mixed

variable {k : ℕ} {ι : Type*}

namespace Harness
variable [Fintype ι] {P : Trials ι} {A : ι → Square k} {δ : ℝ}
  (Q : Harness P A δ) {h : Row k} {S : Set ℝ} {r N n : ℕ} {c t : ℝ}

theorem covered (hs : Q.Seed h S r) (hn : Q.m*N ≤ n) (w : List ι) (ht : t ∈ S)
    (hc : (r : ℝ) + (visits A Q.η h t w n).card ≤ c*N) :
    1 ≤ Q.sumScores hs N c (w.take (Q.m*N)) := by
  let Y := range r ∪ visits A Q.η h t w n
  let J := mask Q.m N Y
  have hj : J ∈ patterns c N := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
    have h' := (mask_card Q.block N Y).trans (card_union_le _ _)
    rw [card_range] at h'
    apply le_trans (Nat.cast_le.mpr h')
    rwa [Nat.cast_add]
  have out (i) (hi : 0 < i) (hl : i < N) (hg : i ∉ J) :
      Q.m*i ∉ Y := fun he ↦ hg (mem_filter.mpr ⟨mem_range.mpr hl,hi.ne',he⟩)
  have hv : Q.valid r N J := by
    refine ⟨by simp [J,mask],by simp [J,mask],?_⟩
    intro i hi hl hg
    exact le_of_not_gt fun h' ↦ out i hi hl hg (mem_union_left _ (mem_range.mpr h'))
  let E : Run Q := ⟨h,S,r,N,J,hs,hv.2.2⟩
  have hf : E.fit (w.take (Q.m*N)) t := by
    refine ⟨ht,?_⟩
    intro i hi hl hg _
    have hi' := Nat.mul_lt_mul_of_pos_left (show i < N from hl) Q.block
    rw [List.take_take,min_eq_left hi'.le]
    by_contra h'
    exact out i hi hl hg (mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (hi'.trans_le hn),h'⟩))
  have hh : Q.score hs N J (w.take (Q.m*N)) = 1 := by
    rw [score,dite_eq_left hv]
    exact ite_eq_left (show ∃ t, E.fit (w.take (Q.m*N)) t from ⟨t,hf⟩)
  exact hh.ge.trans (single_le_sum (f := fun j ↦ Q.score hs N j (w.take (Q.m*N)))
    (fun j _ ↦ Q.score_nn _ _ _ _) hj)

end Harness
end PMix.Window.Mixed
