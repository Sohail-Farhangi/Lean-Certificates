module

public import PMix.SeamEdge

/-! # Tracking the starts of all intervals from the common origin -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem at_left {y : ℝ} (hy : y ∈ Ico 0 (e:ℝ)) (i : Fin (n+1)) :
    C.H.move (B.L i) (C.put 0 y) = C.put (B.L i) y := by
  induction i using Fin.induction with
  | zero => rw [B.start,C.H.zero]
  | succ j ih =>
    calc
      _ = C.H.move (B.w j.castSucc) (C.H.move (B.L j.castSucc) (C.put 0 y)) := by
        rw [B.step,C.H.add]
      _ = _ := by rw [ih,C.bottom_step hy]

theorem at_right {y : ℝ} (hy : y ∈ Ico (-(e:ℝ)) 0) (i : Fin (n+1)) :
    C.H.move (B.R i) (C.put 0 y) = C.put (B.R i) y := by
  refine Fin.reverseInduction ?_ (fun j ih ↦ ?_) i
  · rw [B.finish,C.H.zero]
  calc
    _ = C.H.move (B.w j.succ) (C.H.move (B.R j.succ) (C.put 0 y)) := by
      rw [C.down,C.H.add]
    _ = _ := by rw [ih,C.top_step hy]

end Rows
end Board
end PMix.Sectors
