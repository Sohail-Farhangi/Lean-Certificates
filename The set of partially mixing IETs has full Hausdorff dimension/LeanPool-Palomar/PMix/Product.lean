module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Product with a nondegenerate interval

This is the dimension gain used in §12 when changing the origin of a circle
exchange.  The base set need not be measurable.  At each fixed cover scale,
a slice of any cover of the product covers the base. Integrating that cost
over the second coordinate gives the lower bound.
-/

@[expose] public section

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal

namespace PMix

variable {E : Type*} [MetricSpace E] {s : Set E} {a b : ℝ}

/-- Integrate the costs of the slices at a fixed scale. Measurable hulls
of the vertical projections suffice, even when the cover sets are arbitrary. -/
private theorem slice_cover (d : ℝ≥0) (r z : ℝ≥0∞)
    (hz : ∀ u : ℕ → Set E, s ⊆ ⋃ n, u n → (∀ n, ediam (u n) ≤ r) →
      z ≤ ∑' n, ⨆ _ : (u n).Nonempty, ediam (u n) ^ (d : ℝ))
    (t : ℕ → Set (E × ℝ)) (ht : s ×ˢ Icc a b ⊆ ⋃ n, t n)
    (hr : ∀ n, ediam (t n) ≤ r) :
    z * volume (Icc a b) ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((d : ℝ) + 1) := by
  let v (i : ℕ) := toMeasurable volume (Prod.snd '' t i)
  let f (i : ℕ) : ℝ → ℝ≥0∞ := (v i).indicator fun _ => ediam (t i) ^ (d : ℝ)
  have hv (i : ℕ) : MeasurableSet (v i) := measurableSet_toMeasurable _ _
  have hf (i : ℕ) : Measurable (f i) := measurable_const.indicator (hv i)
  rw [← lintegral_indicator_const measurableSet_Icc]
  calc
    _ ≤ ∫⁻ y, ∑' i, f i y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Icc a b
      swap
      · rw [indicator_of_notMem hy]
        exact bot_le
      rw [indicator_of_mem hy]
      let u (i : ℕ) := {x : E | (x,y) ∈ t i}
      have hu : s ⊆ ⋃ i, u i := by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (show (x,y) ∈ s ×ˢ Icc a b from ⟨hx, hy⟩))
        exact mem_iUnion.mpr ⟨i, hi⟩
      have hdiam (i : ℕ) : ediam (u i) ≤ ediam (t i) := by
        apply ediam_le
        intro x hx x' hx'
        have hxy := edist_le_ediam_of_mem
          (show (x,y) ∈ t i from hx) (show (x',y) ∈ t i from hx')
        rw [Prod.edist_eq] at hxy
        exact (le_max_left _ _).trans hxy
      refine (hz u hu (fun i => (hdiam i).trans (hr i))).trans (ENNReal.tsum_le_tsum ?_)
      intro i
      apply iSup_le
      rintro ⟨x,hx⟩
      have hyv : y ∈ v i := subset_toMeasurable _ _ ⟨(x,y), hx, rfl⟩
      dsimp only [f]
      rw [indicator_of_mem hyv]
      exact ENNReal.rpow_le_rpow (hdiam i) d.2
    _ = ∑' i, ∫⁻ y, f i y := lintegral_tsum fun i => (hf i).aemeasurable
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro i
      dsimp only [f, v]
      rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
      rcases (t i).eq_empty_or_nonempty with he | hne
      · simp [he]
      refine le_iSup_of_le hne ?_
      rw [ENNReal.rpow_add_of_nonneg (d : ℝ) (1 : ℝ) d.2 zero_le_one, ENNReal.rpow_one]
      refine mul_le_mul_right (Real.volume_le_diam _ |>.trans ?_) _
      apply ediam_image_le_iff.mpr
      intro x hx x' hx'
      have hxy := edist_le_ediam_of_mem hx hx'
      rw [Prod.edist_eq] at hxy
      exact (le_max_right _ _).trans hxy

/-- Positive Hausdorff mass in order `d` gives positive mass in order `d+1`
after adjoining a nontrivial closed interval. -/
private theorem dimH_prod_of_measure_pos [MeasurableSpace E] [BorelSpace E]
    (hab : a < b) (d : ℝ≥0) (hd : 0 < μH[d] s) :
    (d : ℝ≥0∞) + 1 ≤ dimH (s ×ˢ Icc a b) := by
  borelize (E × ℝ)
  have hv : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [← ENNReal.coe_one, ← ENNReal.coe_add]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  simp only [hausdorffMeasure_apply, lt_iSup_iff] at hd
  obtain ⟨r, hr, hz⟩ := hd
  refine ne_of_gt ((ENNReal.mul_pos hz.ne' hv.ne').trans_le ?_)
  rw [hausdorffMeasure_apply, NNReal.coe_add, NNReal.coe_one]
  refine le_iSup₂_of_le r hr ?_
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hdiam => ?_
  refine slice_cover d r _ ?_ t ht hdiam
  intro u hu hur
  exact iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le hur le_rfl))

/-- Adjoining the choice of origin gains a full dimension. -/
theorem dimH_prod_Icc_ge (hs : s.Nonempty) (hab : a < b) :
    dimH s + 1 ≤ dimH (s ×ˢ Icc a b) := by
  borelize E
  have hone : 1 ≤ dimH (s ×ˢ Icc a b) := by
    have hzero : 0 < μH[0] s :=
      zero_lt_one.trans_le (one_le_hausdorffMeasure_zero_of_nonempty hs)
    simpa using dimH_prod_of_measure_pos (s := s) hab 0 hzero
  rw [dimH_def, ENNReal.iSup_add]
  refine iSup_le fun d => ?_
  by_cases hd : μH[d] s = ∞
  · simpa only [hd, iSup_pos] using
      dimH_prod_of_measure_pos (s := s) hab d (hd.symm ▸ ENNReal.zero_lt_top)
  · simpa [hd] using hone

/-- The allowed shift interval can depend on the length vector. We do not
need any regularity of its length: countably many uniform lower bounds
cover all positive values. -/
theorem dimH_variable_ge (hs : s.Nonempty) {g : E → ℝ} (hg : ∀ x ∈ s, 0 < g x) :
    dimH s + 1 ≤ dimH {p : E × ℝ | p.1 ∈ s ∧ 0 < p.2 ∧ p.2 < g p.1} := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let v (n : ℕ) := {x ∈ s | r n < g x}
  let w := {p : E × ℝ | p.1 ∈ s ∧ 0 < p.2 ∧ p.2 < g p.1}
  have hcover : s = ⋃ n, v n := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hg x hx)
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
    · exact iUnion_subset fun _ _ hx => hx.1
  have hstep (n : ℕ) (hne : (v n).Nonempty) : dimH (v n) + 1 ≤ dimH w := by
    have hr : 0 < r n := by unfold r; positivity
    refine (dimH_prod_Icc_ge hne (half_lt_self hr)).trans (dimH_mono ?_)
    intro p hp
    exact ⟨hp.1.1, (half_pos hr).trans_le hp.2.1, hp.2.2.trans_lt hp.1.2⟩
  have hone : 1 ≤ dimH w := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hcover ▸ hx : x ∈ ⋃ n, v n)
    exact (le_add_self).trans (hstep n ⟨x,hn⟩)
  have hdim : dimH s = ⨆ n, dimH (v n) := by
    rw [hcover, dimH_iUnion]
  rw [hdim, ENNReal.iSup_add]
  apply iSup_le
  intro n
  rcases (v n).eq_empty_or_nonempty with h | h
  · simpa [h] using hone
  · exact hstep n h

end PMix
