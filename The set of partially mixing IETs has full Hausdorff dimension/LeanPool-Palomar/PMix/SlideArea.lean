module

public import PMix.SlideWeights

/-! # The exact area of a board from its widths and heights -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

theorem image_tile (i : Fin (n+1)) :
    C.read '' C.tile i = Ico (B.L i) (B.L i+B.w i) ×ˢ Ico 0 (B.r i) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p,hp,he⟩
    rw [← he]
    rw [← show C.label p = i from hp]
    refine ⟨?_,C.ht_in p⟩
    change B.L (C.label p)+p.val.1.val.2 ∈ Ico _ _
    exact ⟨le_add_of_nonneg_right p.val.1.property.1,add_lt_add_right p.val.1.property.2 _⟩
  · rintro ⟨⟨hl,hu⟩,hy⟩
    change B.L i ≤ x at hl
    change x < B.L i+B.w i at hu
    have hx : x-B.L i ∈ Ico 0 (B.w i) := ⟨sub_nonneg.mpr hl, by linarith⟩
    refine ⟨C.put (B.L i+(x-B.L i)) y,?_,?_⟩
    · rw [C.coords hx hy]
      rfl
    · rw [C.on_tile hx hy,add_sub_cancel]

theorem tile_area (i : Fin (n+1)) :
    C.area (C.tile i) = ENNReal.ofReal (B.r i * B.w i) := by
  rw [C.area_apply,C.image_tile,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Ico,Real.volume_Ico,add_sub_cancel_left,sub_zero,mul_comm (B.r i),
    ENNReal.ofReal_mul (B.pos i).le]

open scoped Matrix

theorem prob (h : B.r ⬝ᵥ B.w = 1) : IsProbabilityMeasure C.area := by
  constructor
  have he : (univ : Set C.Points) = ⋃ i ∈ Finset.univ, C.tile i := by
    ext p
    simp [tile]
  rw [he,measure_biUnion_finset (fun _ _ _ _ h ↦ C.apart h) (fun i _ ↦ C.mtile i)]
  simp only [C.tile_area]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg
    (B.band.pos.trans_le (B.large i)).le (B.pos i).le)]
  exact (congrArg ENNReal.ofReal h).trans ENNReal.ofReal_one

end PMix.Sectors.Board.Rows
