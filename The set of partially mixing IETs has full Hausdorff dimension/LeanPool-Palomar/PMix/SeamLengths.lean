module

public import PMix.SectorEdges

/-! # Unfolding the two exceptional sides of a reversal into one edge -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

abbrev Strip {m : ℕ} (r : Fin m → ℝ) :=
  {z : Fin m × ℝ // z.2 ∈ Ico 0 (r z.1)}

namespace Board
variable (B : Board e n)

def extent (i : Fin n) := B.r i.castSucc + if i = 0 then B.r (Fin.last n) else 0

theorem left_length (i : Fin n) : B.low i + B.high i = B.extent i := by
  unfold extent low
  rw [B.roof]
  by_cases hi : i = 0
  · subst i
    rw [lower_zero,Fin.val_last,B.last,Fin.val_zero,B.vert.zero,ite_eq_left rfl]
    ring
  rw [lower_pos hi,Fin.val_castSucc,ite_eq_right hi,add_zero]


theorem right_length (i : Fin n) :
    B.low (i+1) + B.high (i-1) = B.extent i := by
  unfold extent low high lower
  rw [add_sub_cancel_right,Fin.val_succ,B.vert.roof i.castSucc,Fin.val_castSucc]
  by_cases hi : i = 0
  · subst i
    have he : ((0:Fin n)-1).val+1 = n := congrArg Fin.val (lower_zero (n:=n))
    rw [he,Fin.val_zero,B.vert.zero,B.last,ite_eq_left rfl]
    ring
  have he : (i-1).val+1 = i.val := congrArg Fin.val (lower_pos hi)
  rw [he,ite_eq_right hi]
  ring

theorem large (i : Fin (n+1)) : B.D ≤ B.r i := by
  cases i using Fin.lastCases with
  | last =>
    rw [B.last]
    exact B.band.above _ (NeZero.pos n) (Nat.lt_succ_self _)
  | cast j =>
    rw [B.roof]
    exact le_add_of_nonneg_of_le (B.a_nonneg _) (B.high_ge _)

end Board
end PMix.Sectors
