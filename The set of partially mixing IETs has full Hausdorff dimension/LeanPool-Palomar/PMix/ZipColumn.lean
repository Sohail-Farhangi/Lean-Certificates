module

public import PMix.ZipUnwrap
public import PMix.ZipSlice

/-! # The old abscissa and elapsed roof time -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


include C in
theorem row_width : base B.w = Ico 0 B.W := by
  have hv := Figure.complement B.w (Fin.last n)
  rw [Figure.finish_right,add_zero] at hv
  have hp : Figure.left B.w = B.L := (positions C).1
  rw [hp,C.leftEnd] at hv
  rw [hv]
  rfl

theorem in_piece (p : C.Points) :
    (C.read p).1 ∈ piece (reversal n).top B.w p.val.1.val.1 := by
  change B.L p.val.1.val.1 + p.val.1.val.2 ∈ _
  rw [← (positions C).1]
  exact piece_offset _ _ _ p.val.1.property

theorem at_piece {x : ℝ} {i : Fin (n+1)}
    (hx : x ∈ piece (reversal n).top B.w i) :
    ∀ t, C.put x (B.r i+t) = C.put ((reversal n).iet B.w x) t := by
  let u := x - position (reversal n).top B.w i
  have hu : u ∈ Ico 0 (B.w i) := piece_offset_iff.mp hx
  have he : x = L (reversal n) B.w i + u := (add_sub_cancel _ _).symm
  intro t
  rw [he]
  have hm := (reversal_valid n).iet_offset B.pos i hu
  change (reversal n).iet B.w (L (reversal n) B.w i + u) = R (reversal n) B.w i + u at hm
  rw [hm]
  rw [(positions C).1,(positions C).2,C.over hu]

theorem read_piece {x y : ℝ} {i : Fin (n+1)}
    (hx : x ∈ piece (reversal n).top B.w i) (hy : y ∈ Ico 0 (B.r i)) :
    C.read (C.put x y) = (x,y) := by
  have hu := piece_offset_iff.mp hx
  have ht : position (reversal n).top B.w = B.L := (positions C).1
  rw [ht] at hu
  simpa only [add_sub_cancel] using C.on_tile hu hy

end Return
end PMix.Zip
