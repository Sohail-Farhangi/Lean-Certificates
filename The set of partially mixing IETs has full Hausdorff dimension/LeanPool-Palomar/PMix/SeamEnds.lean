module

public import PMix.SeamWest

/-! # The bottom and top of the combined strips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)




theorem lower_add (i : Fin n) : lower (i+1) = i.succ := by
  rw [lower,add_sub_cancel_right]

theorem bottom_edge (i : Fin n) {y : ℝ} (hy : y ∈ Ico 0 (e:ℝ)) (b : Bool) :
    B.splitRaw b (i,y) = (if b then lower i else i.castSucc,y) := by
  by_cases hi : i = 0
  · subst i
    have ht (j : Fin (n+1)) : y < B.r j := (hy.2.trans B.ltD).trans_le (B.large _)
    cases b <;> simp [splitRaw,endLabel,ht]
  simp [splitRaw,hi,lower_pos hi]

theorem top_edge (i : Fin n) {y : ℝ} (hy : y ∈ Ico (-(e:ℝ)) 0) (b : Bool) :
    B.splitRaw b (i,B.extent i + y) =
      let j := if b then i.castSucc else lower i
      (j,B.r j + y) := by
  by_cases hi : i = 0
  · subst i
    have ht : ¬ B.extent 0 + y < B.r (endLabel n b) := by
      rw [B.extent_zero b]
      linarith [B.large (endLabel n (!b)),B.ltD,hy.1]
    simp only [splitRaw,ite_true,ite_eq_right ht]
    rw [B.extent_zero b]
    cases b <;> simp [endLabel] <;> ring
  simp [splitRaw,extent,hi,lower_pos hi]

end Board
end PMix.Sectors
