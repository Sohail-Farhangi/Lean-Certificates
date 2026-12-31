module

public import PMix.CollisionNet

/-! # A uniform upper roof collar under any vertical law -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}


open PMix.Variation PMix.Isolation

def collar (L : ℝ) := {p : C.Points | B.r (C.label p) < C.ht p + 2*L}

theorem collar_meas (L : ℝ) : MeasurableSet (C.collar L) :=
  measurableSet_lt ((measurable_of_countable B.r).comp C.mlabel) (C.mht.add measurable_const)

theorem collar_layer (L : ℝ) : C.Layer (C.collar L) := by
  intro p q hl ht
  simp only [collar,mem_ofPred_eq,hl,ht]

theorem collar_bound {L : ℝ} (hL : 0 < L) (hl : ∀ i, 16*L ≤ B.r i)
    [IsProbabilityMeasure ν] (hv : C.Invariant ν) : ν.real (C.collar L) ≤ 1/8 := by
  have he (i) : C.fraction (C.collar L) i ≤ 1/8 := by
    have hs : C.band (C.collar L) i ⊆ Ico (B.r i - 2*L) (B.r i) := by
      intro y hy
      have hz := C.leftMark_at hy.1
      have hh : B.r (C.label (C.leftMark i y)) < C.ht (C.leftMark i y) + 2*L := hy.2
      rw [hz.1,hz.2] at hh
      exact ⟨by linarith,hy.1.2⟩
    rw [fraction,div_le_iff₀ (B.band.pos.trans_le (B.large i))]
    apply (measureReal_mono hs (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
    rw [Real.volume_real_Ico,sub_sub_cancel,max_eq_left (by positivity)]
    linarith [hl i]
  rw [C.layer_mass hv (C.collar_meas _) (C.collar_layer _)]
  apply le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (he i)
    (show 0 ≤ C.weights ν i from measureReal_nonneg))
  rw [← Finset.mul_sum,C.total_weight,mul_one]

end PMix.Sectors.Board.Rows
