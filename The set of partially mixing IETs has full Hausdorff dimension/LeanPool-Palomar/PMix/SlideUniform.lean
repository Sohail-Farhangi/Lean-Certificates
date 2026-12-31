module

public import PMix.SlideBalance
public import PMix.SlideShift

/-! # A vertically invariant law is uniform in the height variable -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

def Invariant (m : Measure C.Points) := ∀ t, MeasurePreserving (C.V.move t) m m

theorem uniform_height [IsFiniteMeasure ν] (h : C.Invariant ν)
    (i : Fin (n+1)) {S : Set ℝ} (hs : S ⊆ Ico 0 (B.r i)) (hm : MeasurableSet S) :
    (volume.real S) * ν.real (C.tile i) =
      B.r i * ν.real (C.tile i ∩ C.ht ⁻¹' S) := by
  have hb := (C.mtile i).inter (hm.preimage C.mht)
  have he : volume S * ν (C.tile i) =
      volume (Ico (0:ℝ) (B.r i)) * ν (C.tile i ∩ C.ht ⁻¹' S) := by
    apply Slicing.compare (C.mtile i) hb C.mht hm measurableSet_Ico
    intro t
    rw [C.shift_height i hs t]
    exact (h t).measure_preimage
      (hb.inter (measurableSet_Ico.preimage (C.mht.sub measurable_const))).nullMeasurableSet
  have ht : 0 < B.r i := B.band.pos.trans_le (B.large i)
  simpa only [measureReal_def,ENNReal.toReal_mul,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ht.le] using congrArg ENNReal.toReal he

end PMix.Sectors.Board.Rows
