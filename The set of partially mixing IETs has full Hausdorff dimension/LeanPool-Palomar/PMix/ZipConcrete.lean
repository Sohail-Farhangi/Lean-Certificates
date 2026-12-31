module

public import PMix.ZipEdges

/-! # The concrete chart satisfies both west rules -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

theorem positions (C : B.Rows) :
    L (reversal n) B.w = B.L ∧ R (reversal n) B.w = B.R := by
  constructor
  · change Figure.left B.w = B.L
    funext i
    induction i using Fin.induction with
    | zero => rw [Figure.begin_left,B.start]
    | succ i ih => rw [Figure.advance,B.step,ih]
  change Figure.right B.w = B.R
  funext i
  refine Fin.reverseInduction ?_ (fun j ih ↦ ?_) i
  · rw [Figure.finish_right,B.finish]
  rw [Figure.retreat,C.down,ih]

theorem concrete (C : B.Rows) (hd : d ≤ e) :
    Over B C.put ∧ Edges B C.H C.put d := by
  refine ⟨fun _ _ hx y ↦ C.over hx y,?_⟩
  intro i y hy u hu
  simpa only [zero_sub] using
    C.west (x := 0) (hu.2.trans hd) ⟨le_rfl,hu.1⟩ hy

end PMix.Zip
