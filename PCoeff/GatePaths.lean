module

public import PCoeff.GateStep
public import PCoeff.GateTree

/-! # Every rounded orbit with a fixed bad-site mask belongs to the tree -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


theorem follows {X : ℕ → Row k} (ha : a + B*a < 1)
    (h0 : ‖X 0‖ + 1 ≤ R)
    (hg : ∀ i < n, Stretch B (F i) ∧ LatticeAction (F i))
    (h : ∀ i < n, X (i+1) = X i ᵥ* F i)
    (hj : ∀ i < n, away a (X i) → i ∈ J) :
    snap (X n) ∈ paths F (charged J {n-1}) B R n := by
  suffices ∀ j ≤ n, snap (X j) ∈ paths F (charged J {n-1}) B R j from this n le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [paths]
    apply mem_gridBox (by rw [sub_zero]; exact grid _)
    rw [sub_zero]
    have hh := norm_sub_le_norm_sub_add_norm_sub (snap (X 0)) (X 0) 0
    rw [sub_zero,sub_zero] at hh
    exact hh.trans (by linarith only [h0,err (X 0)])
  | succ i ih =>
    intro hi
    have hl : i < n := hi
    rw [paths]
    refine mem_biUnion.mpr ⟨_,ih hl.le,?_⟩
    obtain ⟨hs,hlat⟩ := hg i hl
    unfold choices
    split
    · rw [h i hl]; exact box_step hs hlat _
    next he =>
      have hn : i ≠ n-1 := fun hh ↦ he (mem_union_right _ (Finset.mem_singleton.mpr hh))
      rw [Finset.mem_singleton,h i hl]
      apply exact_step hs hlat ha
      · intro hv
        exact he (mem_union_left _ (mem_union_left _ (hj i hl hv)))
      rw [← h i hl]
      intro hv
      exact he (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i+1,hj _ (by omega) hv,rfl⟩)))

end PMix.Window.Gate
