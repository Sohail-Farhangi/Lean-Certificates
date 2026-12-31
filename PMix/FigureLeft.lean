module

public import PMix.ObservationDiagonal
public import PMix.FavorableStage

/-! # The ordered cuts of the two reversal rows -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open scoped Matrix

variable {n : ℕ} (w : Fin (n+1) → ℝ)

def left := position (reversal n).top w
def right := position (reversal n).bottom w

theorem source (i : Fin (n+1)) : left w i = ∑ j ∈ Finset.Iio i, w j := by
  change position (increasing n) w i = _
  rw [increasing_at i,position_at _ _ (by simp [before]),spanLen,before,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]

theorem begin_left : left w 0 = 0 := by
  rw [source]
  have h : Finset.Iio (0 : Fin (n+1)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ hi ↦
      (Fin.zero_le _).not_gt (Finset.mem_Iio.mp hi)
  rw [h,Finset.sum_empty]

theorem advance (i : Fin n) : left w i.succ = left w i.castSucc + w i.castSucc := by
  have he : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  rw [source,source,he,Finset.sum_insert (by simp),add_comm]

end PMix.Reversal.Figure
