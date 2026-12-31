module

public import PMix.SeamTrack

/-! # Horizontal motion throughout a neighborhood of the base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem along_zero {i : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    C.H.move x (C.put (B.L i) y) = C.put (B.L i+x) y := by
  simpa only [add_zero,zero_add] using
    C.along (i := i) (t := x) ⟨le_rfl,B.pos i⟩ (by simpa only [zero_add] using hx) hy

theorem track {x y : ℝ} (hx : x ∈ Ico 0 B.W) (hy : y ∈ Ico (-(e:ℝ)) (e:ℝ)) :
    C.H.move x (C.put 0 y) = C.put x y := by
  rcases lt_or_ge y 0 with hn|hp
  · obtain ⟨i,hi,_⟩ := C.right x hx
    have ht : x - B.R i ∈ Ico 0 (B.w i) :=
      ⟨sub_nonneg.mpr hi.1,by linarith [hi.2]⟩
    have hu : B.r i+y ∈ Ico 0 (B.r i) :=
      ⟨by linarith [hy.1,B.ltD,B.large i],by linarith⟩
    rw [← add_sub_cancel (B.R i) x,C.H.add,C.at_right ⟨hy.1,hn⟩,← C.over_zero,
      C.along_zero ht hu,C.over ht]
  obtain ⟨i,hi,_⟩ := C.left x hx
  have ht : x - B.L i ∈ Ico 0 (B.w i) :=
    ⟨sub_nonneg.mpr hi.1,by linarith [hi.2]⟩
  have hu : y ∈ Ico 0 (B.r i) := ⟨hp,(hy.2.trans B.ltD).trans_le (B.large i)⟩
  rw [← add_sub_cancel (B.L i) x,C.H.add,C.at_left ⟨hp,hy.2⟩,C.along_zero ht hu]

theorem flat {x y t : ℝ} (hx : x ∈ Ico 0 B.W) (ht : x+t ∈ Ico 0 B.W)
    (hy : y ∈ Ico (-(e:ℝ)) (e:ℝ)) :
    C.H.move t (C.put x y) = C.put (x+t) y := by
  rw [← C.track hx hy,← C.H.add,C.track ht hy]

end Rows
end Board
end PMix.Sectors
