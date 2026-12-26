module
public import IET.Cover
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IET.Compress
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b : ℝ}

/-- A cumulative coordinate. Plateaus are allowed. -/
def mass (ν : Measure ℝ) (x : ℝ) := ν.real (Iic x)

omit [IsProbabilityMeasure ν] [NullSingletonClass ν] in
theorem mass_nonneg (x : ℝ) : 0 ≤ mass ν x := measureReal_nonneg

omit [NullSingletonClass ν] in
theorem mass_mono : Monotone (mass ν) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem mass_cont : Continuous (mass ν) := by
  have h (x : ℝ) : mass ν x = ∫ t, (Iic x).indicator (1 : ℝ → ℝ) t ∂ν :=
    (integral_indicator_one measurableSet_Iic).symm
  rw [continuous_iff_continuousAt]
  intro x
  simp_rw [ContinuousAt, show mass ν = _ from funext h]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun _ => (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable
  · exact .of_forall fun s => .of_forall fun t => by
      by_cases ht : t ≤ s <;> simp [indicator, ht]
  · exact integrable_const 1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := ν) x)] with t ht
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne (show t ≠ x from ht) with hlt | hgt
    · filter_upwards [lt_mem_nhds hlt] with s hs
      simp [indicator, hlt.le, hs.le]
    · filter_upwards [gt_mem_nhds hgt] with s hs
      simp [indicator, not_le.mpr hgt, not_le.mpr hs]

def candidates (a b : ℝ) (ν : Measure ℝ) (y : ℝ) :=
  Icc a b ∩ mass ν ⁻¹' Ici (min y 1)

def quant (a b : ℝ) (ν : Measure ℝ) (y : ℝ) := sInf (candidates a b ν y)


omit [NullSingletonClass ν] in
theorem ends (hν : ∀ᵐ x ∂ν, x ∈ Ioo a b) : mass ν a = 0 ∧ mass ν b = 1 := by
  have h₁ : ν (Iic a) = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
    filter_upwards [hν] with x hx using not_le.mpr hx.1)
  have h₂ : ν (Iic b) = 1 := by
    rw [← measure_univ (μ := ν)]
    apply measure_congr
    filter_upwards [hν] with x hx using propext ⟨fun _ => trivial, fun _ => hx.2.le⟩
  simp [mass, measureReal_def, h₁, h₂]

section
variable (hab : a < b) (hν : ∀ᵐ x ∂ν, x ∈ Ioo a b)
include hab hν

theorem quant_mem (y : ℝ) : quant a b ν y ∈ candidates a b ν y := by
  apply (isCompact_Icc.inter_right (isClosed_Ici.preimage (mass_cont (ν := ν)))).sInf_mem
  exact ⟨b, ⟨hab.le, le_rfl⟩, show min y 1 ≤ mass ν b by rw [(ends hν).2]; exact min_le_right _ _⟩

omit [NullSingletonClass ν] [IsProbabilityMeasure ν] hab hν in
theorem quant_le {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ≤ mass ν x) :
    quant a b ν y ≤ x :=
  csInf_le ⟨a, fun _ hz => hz.1.1⟩ ⟨hx, (min_le_left _ _).trans hy⟩

theorem quant_mono : Monotone (quant a b ν) := by
  intro x y hxy
  have hy := quant_mem hab hν y
  exact csInf_le ⟨a, fun _ hz => hz.1.1⟩ ⟨hy.1, (min_le_min_right 1 hxy).trans hy.2⟩

theorem mass_quant {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : mass ν (quant a b ν y) = y := by
  have h := quant_mem hab hν y
  have he := ends hν
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hab.le (mass_cont (ν := ν)).continuousOn
    (show y ∈ Icc (mass ν a) (mass ν b) by rw [he.1, he.2]; exact hy)
  exact le_antisymm ((mass_mono (quant_le hx ex.ge)).trans ex.le)
    ((min_eq_left hy.2).symm.le.trans h.2)
end


abbrev uniform : Measure ℝ := volume.restrict (Ioo 0 1)

theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioo]

theorem uniform_mem : ∀ᵐ x ∂uniform, x ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

section
variable (hab : a < b) (hν : ∀ᵐ x ∂ν, x ∈ Ioo a b)
include hab hν

theorem quant_iff {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    quant a b ν y ≤ x ↔ y ≤ mass ν x := by
  constructor
  · intro h
    exact (mass_quant hab hν (Ioo_subset_Icc_self hy)).symm.le.trans (mass_mono h)
  · intro h
    rcases le_total b x with hx | hx
    · exact (quant_mem hab hν y).1.2.trans hx
    exact quant_le ⟨le_of_not_gt fun hx' => hy.1.not_ge
      ((h.trans (mass_mono hx'.le)).trans (ends hν).1.le), hx⟩ h

theorem quant_pres : MeasurePreserving (quant a b ν) uniform ν := by
  have := uniform_prob
  have hq := (quant_mono hab hν).measurable
  refine ⟨hq, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply hq measurableSet_Iic]
  have he : quant a b ν ⁻¹' Iic x =ᵐ[uniform] Iic (mass ν x) := by
    filter_upwards [uniform_mem] with y hy using propext (quant_iff hab hν hy)
  have hx : mass ν x ≤ 1 := measureReal_le_one
  rw [measure_congr he, uniform, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    inf_eq_right.mpr hx, Real.volume_Ioc, sub_zero]
  exact ENNReal.ofReal_toReal (measure_ne_top ν _)

theorem mass_pres : MeasurePreserving (mass ν) ν uniform := by
  refine ⟨mass_cont.measurable, ?_⟩
  have hq := quant_pres hab hν
  conv_lhs => arg 2; rw [← hq.map_eq]
  rw [Measure.map_map mass_cont.measurable hq.measurable]
  exact (Measure.map_congr (show mass ν ∘ quant a b ν =ᵐ[uniform] id by
    filter_upwards [uniform_mem] with y hy using mass_quant hab hν (Ioo_subset_Icc_self hy))).trans
    Measure.map_id

theorem quant_mass : quant a b ν ∘ mass ν =ᵐ[ν] id := by
  have hq := quant_pres hab hν
  suffices h : quant a b ν ∘ mass ν =ᵐ[uniform.map (quant a b ν)] id by
    rw [hq.map_eq] at h
    exact h
  apply (ae_map_iff hq.measurable.aemeasurable
    (measurableSet_eq_fun (hq.measurable.comp mass_cont.measurable) measurable_id)).mpr
  filter_upwards [uniform_mem] with y hy
  simp only [Function.comp_apply, mass_quant hab hν (Ioo_subset_Icc_self hy), id_eq]

end

end
end IET.Compress
