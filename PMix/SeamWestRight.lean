module

public import PMix.SeamLay

/-! # The two right end columns are on a common vertical orbit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem right_zero {x : ℝ} (hx : x ∈ Ico (-(e:ℝ)) 0) (y : ℝ) :
    C.put (B.L (Fin.last n) + (B.w (Fin.last n) + x)) (y - B.r 0) =
      C.put (B.L 0 + (B.w 0 + x)) y := by
  have hx' : B.w 0 + x ∈ Ico 0 (B.w 0) :=
    ⟨by linarith [hx.1,B.wide 0],by linarith [hx.2]⟩
  have h := C.over hx' (y - B.r 0)
  rw [add_sub_cancel,← add_assoc (B.R _),C.rightEnd] at h
  rw [h,← add_assoc,C.leftEnd]

theorem right_split (q : Fin n) {x : ℝ} (hx : x ∈ Ico (-(e:ℝ)) 0) (z : ℝ) :
    let p := B.splitRaw false (q,z)
    C.put (B.L p.1 + (B.w p.1 + x)) p.2 =
    C.put (B.L (lower (q+1)) + x) z := by
  simp only [lower,add_sub_cancel_right,B.step,add_assoc]
  by_cases hq : q = 0
  · subst q
    by_cases hz : z < B.r 0
    · simp [splitRaw,endLabel,hz]
    simpa [splitRaw,endLabel,hz] using C.right_zero hx z
  simp [splitRaw,hq]

theorem lay_right (p : SignedStrip B.low B.high) {x : ℝ}
    (hx : x ∈ Ico (-(e:ℝ)) 0) :
    C.lay (B.westRight p) (B.w (B.westRight p).val.1+x) =
      B.right C.put (sector p.val.1 p.val.2) x p.val.2 := by
  have hs (i : Fin (n+1)) : B.w i + x ∈ Ico 0 (B.w i) :=
    ⟨by linarith [hx.1,B.wide i],by linarith [hx.2]⟩
  rw [C.lay_in _ (hs _),B.right_eq]
  have he : farIndex p.val.1 p.val.2 + 1 = sector p.val.1 p.val.2 := by
    unfold farIndex sector
    split
    · exact sub_add_cancel _ _
    rw [add_assoc,one_add_one_eq_two]
  have hh := C.right_split (farIndex p.val.1 p.val.2) hx
    (B.low (sector p.val.1 p.val.2) + p.val.2)
  dsimp only at hh
  rw [he] at hh
  exact hh

end Rows
end Board
end PMix.Sectors
