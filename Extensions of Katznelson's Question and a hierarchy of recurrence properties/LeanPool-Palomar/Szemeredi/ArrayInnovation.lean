module
public import Szemeredi.ArraySampler
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Independent innovations from posterior draws

Given an observation with the local projection property, adjoin an
independent auxiliary draw. A randomized key independent of its strict
parents is then independent of the entire exterior field.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω U P : Type*} {m r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace P]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]
  {p : Ω → P} {key : Ω × U → unitInterval}
  {B : Set Ω} {D : Set unitInterval}

theorem RelativeTo.auxiliary (h : RelativeTo μ m r (observed p))
    (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : Measurable p) (hk : Measurable key)
    (hfix : ∀ u, Measurable[m] (fun x => key (x,u)))
    (hb : MeasurableSet[r] B) (hd : MeasurableSet D) :
    (∫ z in key ⁻¹' D, residual μ (observed p) B z.1 ∂μ.prod ν) = 0 := by
  let f := residual μ (observed p) B
  have hf : Integrable (fun z : Ω × U => f z.1) (μ.prod ν) :=
    (integrable_residual (hr _ hb)).comp_fst ν
  rw [← integral_indicator (hk hd), integral_prod_symm _ (hf.indicator (hk hd))]
  refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  let C := (fun x => key (x,u)) ⁻¹' D
  have hc : MeasurableSet[m] C := hfix u hd
  change (∫ x, C.indicator f x ∂μ) = 0
  rw [integral_indicator (hm _ hc), setIntegral_residual_comm hp.comap_le (hr _ hb) (hm _ hc)]
  exact h.setIntegral_residual hm hr hc hb

omit [IsProbabilityMeasure ν] in
theorem projected_key_integral (hp : Measurable p)
    (hpair : MeasurePreserving (fun z => (p z.1,key z)) (μ.prod ν) ((μ.map p).prod volume))
    (hb : MeasurableSet B) (hd : MeasurableSet D) :
    (∫ z in key ⁻¹' D, μ[bit B | observed p] z.1 ∂μ.prod ν) = μ.real B * volume.real D := by
  obtain ⟨g,hg,he⟩ := (show StronglyMeasurable[observed p] μ[bit B | observed p] from
    stronglyMeasurable_condExp).exists_eq_measurable_comp
  have ht : (∫ t, g t ∂μ.map p) = μ.real B := by
    rw [integral_map hp.aemeasurable hg.aestronglyMeasurable]
    change (∫ x, (g ∘ p) x ∂μ) = _
    rw [← he, integral_condExp hp.comap_le]
    simp [bit, integral_indicator hb, measureReal_def]
  have hv : (∫ u, bit D u ∂volume) = volume.real D := by
    simp [bit, integral_indicator hd, measureReal_def]
  rw [he, ← ht, ← hv, ← integral_prod_mul, ← hpair.map_eq]
  have hm : Measurable (fun z : P × unitInterval => g z.1 * bit D z.2) :=
    (hg.measurable.comp measurable_fst).mul ((measurable_const.indicator hd).comp measurable_snd)
  rw [integral_map hpair.measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator ((show Measurable key from measurable_snd.comp hpair.measurable) hd)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases h : key z ∈ D <;> simp [bit,h]

theorem RelativeTo.innovation (h : RelativeTo μ m r (observed p))
    (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : Measurable p)
    (hfix : ∀ u, Measurable[m] (fun x => key (x,u)))
    (hpair : MeasurePreserving (fun z => (p z.1,key z)) (μ.prod ν) ((μ.map p).prod volume))
    (hb : MeasurableSet[r] B) (hd : MeasurableSet D) :
    (μ.prod ν) (key ⁻¹' D ∩ Prod.fst ⁻¹' B) = volume D * μ B := by
  have hk : Measurable key := measurable_snd.comp hpair.measurable
  have hi : Integrable (fun z : Ω × U => bit B z.1) (μ.prod ν) :=
    (integrable_bit (hr _ hb)).comp_fst ν
  have he : Integrable (fun z : Ω × U => μ[bit B | observed p] z.1) (μ.prod ν) :=
    integrable_condExp.comp_fst ν
  have hz := h.auxiliary (ν := ν) hm hr hp hk hfix hb hd
  simp only [residual,Pi.sub_apply] at hz
  rw [integral_sub hi.integrableOn he.integrableOn, projected_key_integral hp hpair (hr _ hb) hd,
    sub_eq_zero] at hz
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,mul_comm,← measureReal_def,← measureReal_def,
    ← measureReal_def,← hz]
  rw [← integral_indicator (hk hd)]
  have hfun : (key ⁻¹' D).indicator (fun z : Ω × U => bit B z.1) =
      bit (key ⁻¹' D ∩ Prod.fst ⁻¹' B) := by
    ext z
    by_cases h₁ : key z ∈ D <;> by_cases h₂ : z.1 ∈ B <;> simp [bit,h₁,h₂]
  rw [hfun]
  simp [bit, integral_indicator ((hk hd).inter (measurable_fst (hr _ hb))),measureReal_def]

end Szemeredi.Seeds
