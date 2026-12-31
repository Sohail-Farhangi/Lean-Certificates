module

public import PMix.ZipCrossing

/-! # All short westward steps under a change of chart -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

namespace Model
variable (F : Model B H P d) (C : B.Rows)
include F

theorem on_lay (p : Strip B.r) {x s : ℝ}
    (hx : x ∈ Ico 0 (B.w p.val.1)) (hs : x+s ∈ Ico 0 (B.w p.val.1)) :
    draw C P (C.H.move s (C.lay p x)) = H.move s (draw C P (C.lay p x)) := by
  rw [C.along_lay,C.lay_in p hx,C.lay_in p hs,F.over.draw_put C (B.inside hx),
    F.over.draw_put C (B.inside hs),F.along _ _ _ _ hx hs p.property]

theorem through (p : Strip B.r) {x u : ℝ}
    (hx : x ∈ Ico 0 (B.w p.val.1)) (hu : u ∈ Ioc 0 d) :
    draw C P (C.H.move (-u) (C.lay p x)) = H.move (-u) (draw C P (C.lay p x)) := by
  rcases le_or_gt u x with h|h
  · exact F.on_lay C p hx ⟨by linarith,by linarith [hx.2,hu.1]⟩
  have hs : x + -x ∈ Ico 0 (B.w p.val.1) := by
    rw [add_neg_cancel]
    exact ⟨le_rfl,B.pos _⟩
  have he : u-x ∈ Ioc 0 d := ⟨by linarith,by linarith [hx.1,hu.2]⟩
  rw [show -u = -x + -(u-x) by ring,C.H.add,H.add,← F.on_lay C p hx hs,
    C.along_lay,add_neg_cancel]
  exact F.left_step C p he

theorem short (z : C.Points) {u : ℝ} (hu : u ∈ Ioc 0 d) :
    draw C P (C.H.move (-u) z) = H.move (-u) (draw C P z) := by
  let p := C.swap.symm z
  have he : C.lay p.val.1 p.val.2 = z :=
    (RoofMap.realize_put C.swap p).trans (C.swap.apply_symm_apply z)
  rw [← he]
  exact F.through C p.val.1 p.property hu

end Model
end PMix.Zip
