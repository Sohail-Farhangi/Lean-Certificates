module

public import PMix.SeamEnds

/-! # Horizontal gluing across each source cut near the base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)





theorem glue_bottom (i : Fin n) {y : ℝ} (hy : y ∈ Ico 0 (e:ℝ)) :
    ∃ p : Strip B.r, p.val = (i.castSucc,y) ∧ (B.glue p).val = (i.succ,y) := by
  let j := i+1
  have hn : y - B.low j < 0 := by linarith [B.low_ge j,hy.2,B.ltD]
  have hs : y - B.low j ∈ Ico (-B.low j) (B.high j) :=
    ⟨by linarith [hy.1],by linarith [B.high_ge j,B.band.pos]⟩
  let p : SignedStrip B.low B.high := ⟨(j,y-B.low j),hs⟩
  refine ⟨B.westRight p,?_,?_⟩
  · rw [B.right_eq]
    change B.splitRaw false (farIndex j (y-B.low j),B.low (sector j (y-B.low j)) + (y-B.low j)) = _
    rw [farIndex,sector,ite_eq_left hn,ite_eq_left hn,add_sub_cancel,
      show j-1=i from add_sub_cancel_right i 1]
    exact B.bottom_edge i hy false
  rw [B.glue_eq,B.left_eq]
  change B.splitRaw true (j,B.low j + (y-B.low j)) = _
  rw [add_sub_cancel,B.bottom_edge j hy true]
  simp [j,lower_add]

end Board
end PMix.Sectors
