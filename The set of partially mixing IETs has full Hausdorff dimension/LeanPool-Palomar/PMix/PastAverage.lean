module

public import PMix.Graph

/-! # Selecting a depth in the limiting past

For a closed condition null in a weak limit of averages, arbitrarily late
single depths make the condition as rare as desired. The windows may be
arbitrary finite sets: only their left endpoints have to tend to infinity.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

variable {Y : Type*} [MeasurableSpace Y]

def lawMean (L : ℕ → ProbabilityMeasure Y) (W : Finset ℕ) (hw : W.Nonempty) :
    ProbabilityMeasure Y :=
  ⟨(W.card : ℝ≥0∞)⁻¹ • ∑ i ∈ W, (L i : Measure Y), by
    have h : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hw).ne'
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)]⟩

theorem lawMean.exists_le (L : ℕ → ProbabilityMeasure Y) (W : Finset ℕ) (hw : W.Nonempty)
    (C : Set Y) : ∃ i ∈ W, (L i : Measure Y) C ≤ (lawMean L W hw : Measure Y) C := by
  obtain ⟨i,hi,hm⟩ := W.exists_min_image (fun j ↦ (L j : Measure Y) C) hw
  have h : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hw).ne'
  refine ⟨i,hi,?_⟩
  change (L i : Measure Y) C ≤ ((W.card : ℝ≥0∞)⁻¹ • ∑ j ∈ W, (L j : Measure Y)) C
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hb := Finset.sum_le_sum hm
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _), one_mul] using
    mul_le_mul_right hb (W.card : ℝ≥0∞)⁻¹

variable [PseudoMetricSpace Y] [BorelSpace Y]

def PastLimit (L : ℕ → ProbabilityMeasure Y) (P : ProbabilityMeasure Y) : Prop :=
  ∃ (W : ℕ → Finset ℕ) (hw : ∀ j, (W j).Nonempty),
    (∀ N, ∀ᶠ j in atTop, ∀ a ∈ W j, N ≤ a) ∧
    Tendsto (fun j ↦ lawMean L (W j) (hw j)) atTop (𝓝 P)

theorem PastLimit.rare {L : ℕ → ProbabilityMeasure Y} {P : ProbabilityMeasure Y}
    (hl : PastLimit L P) {C : Set Y} (hc : IsClosed C) (hz : (P : Measure Y) C = 0)
    {δ : ℝ} (hd : 0 < δ) (N : ℕ) : ∃ i ≥ N, (L i : Measure Y).real C < δ := by
  obtain ⟨W,hw,hN,ht⟩ := hl
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hc
  rw [hz] at hu
  obtain ⟨j,hj,hj'⟩ :=
    ((hN N).and (eventually_lt_of_limsup_lt (hu.trans_lt (ENNReal.ofReal_pos.mpr hd)))).exists
  obtain ⟨i,hi,hmin⟩ := lawMean.exists_le L (W j) (hw j) C
  exact ⟨i,hj i hi,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
    (hmin.trans_lt hj')⟩

end PMix
