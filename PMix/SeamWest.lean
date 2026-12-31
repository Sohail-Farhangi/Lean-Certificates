module

public import PMix.SeamWestLeft
public import PMix.SeamWestRight

/-! # The westward crossing formula -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem west {a x y : ℝ} {i : Fin n} (ha : a ≤ e) (hx : x ∈ Ico 0 a)
    (hy : y ∈ Ico (-B.low i) (B.high i)) :
    C.H.move (-a) (B.left C.put i x y) =
      B.right C.put (sector i y) (x - a) y := by
  let p : SignedStrip B.low B.high := ⟨(i,y),hy⟩
  have hl : x ∈ Ico 0 (e:ℝ) := ⟨hx.1,hx.2.trans_le ha⟩
  have hr : x + -a ∈ Ico (-(e:ℝ)) 0 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hh := C.one_step p x (-a)
  rw [C.lay_left p hl,C.lay_right p hr] at hh
  exact hh

end Rows
end Board
end PMix.Sectors
