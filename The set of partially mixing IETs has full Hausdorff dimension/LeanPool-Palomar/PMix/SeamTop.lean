module

public import PMix.SeamEnds

/-! # Horizontal gluing across each destination cut near the base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)





theorem glue_top (i : Fin n) {y : ℝ} (hy : y ∈ Ico (-(e:ℝ)) 0) :
    ∃ p : Strip B.r, p.val = (i.succ,B.r i.succ+y) ∧
      (B.glue p).val = (i.castSucc,B.r i.castSucc+y) := by
  have hn : ¬ B.high i + y < 0 := by linarith [B.high_ge i,hy.1,B.ltD]
  have hs : B.high i + y ∈ Ico (-B.low i) (B.high i) :=
    ⟨by linarith [B.low_ge i,B.band.pos],by linarith [hy.2]⟩
  let p : SignedStrip B.low B.high := ⟨(i,B.high i+y),hs⟩
  refine ⟨B.westRight p,?_,?_⟩
  · rw [B.right_eq]
    have hr := B.right_length (i+1)
    rw [add_sub_cancel_right,add_assoc,one_add_one_eq_two] at hr
    change B.splitRaw false (farIndex i (B.high i+y),B.low (sector i (B.high i+y)) +
      (B.high i+y)) = _
    rw [farIndex,sector,ite_eq_right hn,ite_eq_right hn,← add_assoc,hr,
      B.top_edge (i+1) hy false]
    simp [lower_add]
  rw [B.glue_eq,B.left_eq]
  change B.splitRaw true (i,B.low i + (B.high i+y)) = _
  rw [← add_assoc,B.left_length]
  exact B.top_edge i hy true

end Board
end PMix.Sectors
