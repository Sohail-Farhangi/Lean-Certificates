module

public import PMix.SlideTile

/-! # A window shifted without leaving the same rectangle -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

theorem shift_height (i : Fin (n+1)) {S : Set ℝ} (hs : S ⊆ Ico 0 (B.r i))
    (t : ℝ) :
    {p | p ∈ C.tile i ∧ C.ht p + t ∈ S} =
      C.V.move t ⁻¹' {p | p ∈ (C.tile i ∩ C.ht ⁻¹' S) ∧ C.ht p - t ∈ Ico 0 (B.r i)} := by
  ext p
  change (C.label p = i ∧ C.ht p+t ∈ S) ↔
    (C.label (C.V.move t p) = i ∧ C.ht (C.V.move t p) ∈ S) ∧
      C.ht (C.V.move t p)-t ∈ Ico 0 (B.r i)
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨he,hy⟩ := C.rise p t (by rw [hp]; exact hs h)
    rw [he,hy,add_sub_cancel_right]
    exact ⟨⟨hp,h⟩,by rw [← hp]; exact C.ht_in p⟩
  rintro ⟨⟨hp,h⟩,ht⟩
  have he := C.rise (C.V.move t p) (-t) (by rw [hp,← sub_eq_add_neg]; exact ht)
  rw [← C.V.add,add_neg_cancel,C.V.zero] at he
  rw [he.1,he.2,add_assoc,neg_add_cancel,add_zero]
  exact ⟨hp,h⟩

end PMix.Sectors.Board.Rows
