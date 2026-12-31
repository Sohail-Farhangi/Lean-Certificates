module

public import PMix.TileFlat

/-! # Separating two portions of a tower by a single layer -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


variable [Countable K] [IsProbabilityMeasure C.area] {E F Z : Set C.Points}

theorem flat_product (h : C.Flat E) (he : MeasurableSet E)
    (hl : C.Layer F) (hf : MeasurableSet F) (i : Fin (n+1)) :
    C.area.real (C.tile i ∩ F) * C.area.real (C.tile i ∩ E) =
      C.area.real (C.tile i) * C.area.real ((C.tile i ∩ F) ∩ E) := by
  have ha := C.flat_height h he i (S:=C.band F i) inter_subset_left (C.band_meas hf i)
  have hb := C.uniform_height C.v_area i (S:=C.band F i)
    inter_subset_left (C.band_meas hf i)
  rw [C.band_eq hl] at ha hb
  apply mul_left_cancel₀ (B.band.pos.trans_le (B.large i)).ne'
  rw [← mul_assoc,← hb, mul_left_comm (B.r i), ← ha]
  ring

theorem layer_error {G : Set C.Points} (h : C.Flat E) (he : MeasurableSet E)
    (hl : C.Layer F) (hf : MeasurableSet F) (i : Fin (n+1))
    (hg : G ⊆ F ∪ Z) (hz : F ∩ E ⊆ Z) :
    C.area.real (C.tile i ∩ G) * C.area.real (C.tile i ∩ E) ≤ 2*C.area.real Z := by
  have ha : C.tile i ∩ G ⊆ (C.tile i ∩ F) ∪ Z :=
    fun _ a ↦ (hg a.2).imp (And.intro a.1) id
  have hb : (C.tile i ∩ F) ∩ E ⊆ Z := fun _ a ↦ hz ⟨a.1.2,a.2⟩
  have hu (V : Set C.Points) : C.area.real V ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono ha).trans
    (measureReal_union_le _ _)) measureReal_nonneg).trans ?_
  rw [add_mul,C.flat_product h he hl hf,two_mul]
  exact add_le_add ((mul_le_of_le_one_left measureReal_nonneg (hu _)).trans
    (measureReal_mono hb)) (mul_le_of_le_one_right measureReal_nonneg (hu _))

end PMix.Sectors.Board.Rows
