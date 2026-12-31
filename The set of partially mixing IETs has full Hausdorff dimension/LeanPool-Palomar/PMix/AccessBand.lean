module

public import PMix.AccessFault

/-! # Using the area of a layer to select a single label -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable [Countable K] [IsProbabilityMeasure C.area] {δ ε t : ℝ} {E : Set C.Points}

theorem small_layer (hm : MeasurableSet E) (he : C.Layer E)
    (h : ∀ i, C.fraction E i ≤ ε) : C.area.real E ≤ ε := by
  rw [C.layer_mass C.v_area hm he]
  apply le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (h i) (show 0 ≤ C.weights C.area i from measureReal_nonneg))
  rw [← Finset.mul_sum,C.total_weight,mul_one]

theorem large_band (hm : MeasurableSet E) (he : C.Layer E) (h : ε < C.area.real E)
    (hr : ∀ i, δ ≤ B.r i) (hb : 0 < ε) :
    ∃ i, ε * δ < volume.real (C.band E i) := by
  by_contra! hn
  apply h.not_ge (C.small_layer hm he fun i ↦ ?_)
  rw [fraction,div_le_iff₀ (B.band.pos.trans_le (B.large i))]
  exact (hn i).trans (mul_le_mul_of_nonneg_left (hr i) hb.le)

theorem small_loss (hr : ∀ i, δ ≤ B.r i) (hb : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε * δ) : C.area.real (C.loss t) ≤ ε := by
  apply C.small_layer (C.mloss _) (C.loss_layer _)
  intro i
  rw [fraction,div_le_iff₀ (B.band.pos.trans_le (B.large i))]
  have hs : C.band (C.loss t) i ⊆ Ico (B.r i-t) (B.r i) := by
    intro y hy
    have hz := C.leftMark_at hy.1
    have hh : B.r (C.label (C.leftMark i y)) ≤ C.ht (C.leftMark i y) + t := hy.2
    rw [hz.1,hz.2] at hh
    exact ⟨by linarith,hy.1.2⟩
  apply (measureReal_mono hs (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans
  rw [Real.volume_real_Ico,sub_sub_cancel,max_eq_left ht]
  exact hu.trans (mul_le_mul_of_nonneg_left (hr i) hb.le)

theorem core_band (hm : MeasurableSet E) (he : C.Layer E)
    (hr : ∀ i, δ ≤ B.r i) (hb : 0 < ε)
    (ht : 0 ≤ t) (hu : t ≤ ε * δ) (h : 2*ε < C.area.real (C.fault E t)) :
    ∃ i, ε * δ < volume.real (C.band (C.core E t) i) := by
  have hs : C.fault E t ⊆ C.core E t ∪ C.loss t := by
    intro p hp
    exact (lt_or_ge (C.ht p + t) (B.r (C.label p))).imp (fun a ↦ ⟨hp,a⟩) id
  have hh := (measureReal_mono (μ := C.area) hs).trans (measureReal_union_le _ _)
  exact C.large_band (C.mcore hm _) (C.core_layer he ht)
    (by linarith [C.small_loss hr hb ht hu]) hr hb

end PMix.Sectors.Board.Rows
