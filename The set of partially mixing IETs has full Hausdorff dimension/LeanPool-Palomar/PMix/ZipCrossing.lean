module

public import PMix.ZipModel

/-! # Crossing a signed edge under a change of chart -/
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

theorem signed_step (p : SignedStrip B.low B.high) {u : ℝ} (hu : u ∈ Ioc 0 d) :
    draw C P (C.H.move (-u) (C.lay (B.westLeft p) 0)) =
      H.move (-u) (draw C P (C.lay (B.westLeft p) 0)) := by
  have hs : u ≤ (e:ℝ) := hu.2.trans F.small
  have hx : (0:ℝ) ∈ Ico 0 u := ⟨le_rfl,hu.1⟩
  have hc : (0:ℝ) ∈ Ico 0 (e:ℝ) := ⟨le_rfl,hu.1.trans_le hs⟩
  have hr : -u ∈ Ico (-(e:ℝ)) 0 := ⟨neg_le_neg hs,neg_neg_of_pos hu.1⟩
  rw [C.lay_left p hc,C.west hs hx p.property,zero_sub,Board.right,Board.left,
    F.over.draw_put C (B.behind _ hr),F.over.draw_put C (B.inside (B.short hc _))]
  exact (F.edges _ _ p.property u hu).symm

theorem left_step (p : Strip B.r) {u : ℝ} (hu : u ∈ Ioc 0 d) :
    draw C P (C.H.move (-u) (C.lay p 0)) =
      H.move (-u) (draw C P (C.lay p 0)) := by
  have hs : Function.Surjective B.westLeft :=
    (B.leftJoin.symm.trans (B.stack true)).surjective
  obtain ⟨q,rfl⟩ := hs p
  exact F.signed_step C q hu

end Model
end PMix.Zip
