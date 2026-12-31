module

public import PMix.SlideWeights
public import PMix.SlideLayer

/-! # Heights split a horizontal layer into label weights -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

def fraction (E : Set C.Points) (i : Fin (n+1)) := volume.real (C.band E i) / B.r i

theorem fraction_le (E : Set C.Points) (i : Fin (n+1)) : C.fraction E i ≤ 1 := by
  have hp := B.band.pos.trans_le (B.large i)
  rw [fraction,div_le_iff₀ hp,one_mul]
  apply (measureReal_mono (show C.band E i ⊆ Ico 0 (B.r i) from inter_subset_left)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
  simp [Real.volume_real_Ico,hp.le]

theorem layer_mass [IsFiniteMeasure ν] (h : C.Invariant ν) {E : Set C.Points}
    (hm : MeasurableSet E) (he : C.Layer E) :
    ν.real E = ∑ i, C.fraction E i * C.weights ν i := by
  rw [C.split_real hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh := C.uniform_height (S := C.band E i) h i inter_subset_left (C.band_meas hm i)
  rw [C.band_eq he i] at hh
  rw [fraction,weights,div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ (B.band.pos.trans_le
    (B.large i)).ne']

end PMix.Sectors.Board.Rows
