module

public import PMix.ZipChart

/-! # Zipper increments of an even reversal -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal PMix.Wedge Set
open scoped Matrix

variable {n : ℕ} {r : Fin (n+1) → ℝ} {a : ℕ → ℝ}

def inc (n : ℕ) (a : ℕ → ℝ) (i : Fin (n+1)) := a (i.val+1) - a i.val

theorem left_inc (hz : a 0 = 0) (i : Fin (n+1)) :
    L (reversal n) (inc n a) i = a i.val := by
  change Figure.left (inc n a) i = _
  induction i using Fin.induction with
  | zero => rw [Figure.begin_left,Fin.val_zero,hz]
  | succ j ih =>
    rw [Figure.advance,ih,inc,Fin.val_succ,Fin.val_castSucc,add_sub_cancel]

theorem total_inc (n : ℕ) (hz : a 0 = 0) : total (inc n a) = a (n+1) := by
  have h := Figure.complement (inc n a) (Fin.last n)
  rw [Figure.finish_right,add_zero] at h
  change L (reversal n) (inc n a) (Fin.last n) + _ = _ at h
  rw [left_inc hz,inc,Fin.val_last,add_sub_cancel] at h
  exact h.symm

theorem right_inc (hz : a 0 = 0) (i : Fin (n+1)) :
    R (reversal n) (inc n a) i = a (n+1) - a (i.val+1) := by
  have h := Figure.complement (inc n a) i
  change L (reversal n) (inc n a) i + inc n a i + R (reversal n) (inc n a) i = _ at h
  rw [total_inc n hz,left_inc hz,inc,add_sub_cancel] at h
  linarith only [h]

theorem roof_inc (h : Vertices r a) :
    roof (reversal n) (inc n a) = r := by
  funext i
  rw [roof,left_inc h.zero,right_inc h.zero,h.roof]
  ring

end PMix.Zip
