module

public import PMix.SeamLay

/-! # Identifying the two left end columns along a vertical orbit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem left_zero (x y : ℝ) (hx : x ∈ Ico 0 (e:ℝ)) :
    C.put (B.L (Fin.last n) + x) (B.a n + y) =
      C.put (B.L 0 + x) (B.a 0 + y) := by
  rw [← B.last,C.over (B.short hx _),B.finish,B.start,B.vert.zero,zero_add,zero_add]

theorem lay_left (p : SignedStrip B.low B.high) {x : ℝ} (hx : x ∈ Ico 0 (e:ℝ)) :
    C.lay (B.westLeft p) x = B.left C.put p.val.1 x p.val.2 := by
  rw [C.lay_in _ (B.short hx _),B.left_eq]
  rcases p with ⟨⟨i,y⟩,_⟩
  by_cases hi : i = 0
  · subst i
    by_cases hy : B.a n + y < B.a n
    · simpa [splitRaw,endLabel,low,B.last,Board.left,hy] using C.left_zero x y hx
    simp [splitRaw,endLabel,low,B.last,Board.left,hy,B.vert.zero]
  simp [splitRaw,hi,low,lower_pos hi,Board.left]

end Rows
end Board
end PMix.Sectors
