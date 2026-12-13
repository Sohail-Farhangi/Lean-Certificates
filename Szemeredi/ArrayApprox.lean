module
public import Szemeredi.ArrayLocal
public import Mathlib.Data.Set.FiniteExhaustion

/-! # L¹ approximation on a finite list of events -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} {𝒞 : Set (Set Ω)} {f g : Ω → ℝ}

theorem setIntegral_dist (hf : Integrable f μ) (hg : Integrable g μ)
    (D : Set Ω) :
    |(∫ x in D, f x ∂μ) - ∫ x in D, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun x => abs_nonneg _)

variable [IsProbabilityMeasure μ]

/-- The finite subfamily is independent of the set over which the
integral of the approximation error will be tested. -/
theorem finite_approx (hm : m ≤ m₀) (hc : 𝒞.Countable) (he : m = generateFrom 𝒞)
    (hf : Measurable[m] f) (hi : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ⊆ 𝒞, C.Finite ∧ ∃ g : Ω → ℝ, Measurable[generateFrom C] g ∧
      Integrable g μ ∧ (∫ x, |g x - f x| ∂μ) < ε := by
  let K := hc.finiteExhaustion
  have hs : ∀ n, K n ⊆ 𝒞 := fun n => (subset_iUnion K n).trans K.iUnion_eq.subset
  let F : Filtration ℕ m₀ :=
    { seq := fun n => generateFrom (K n)
      mono' := fun _ _ h => generateFrom_mono (K.mono h)
      le' := fun n => (generateFrom_mono (hs n)).trans (he ▸ hm) }
  have hF : (⨆ n, F n) = m := by
    change (⨆ n, generateFrom (K n)) = m
    rw [iSup_generateFrom, K.iUnion_eq, ← he]
  have hs' : StronglyMeasurable[⨆ n, F n] f := hF ▸ hf.stronglyMeasurable
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hi.tendsto_eLpNorm_condExp hs')
  rw [ENNReal.toReal_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨K n, hs n, K.finite n, μ[f | F n], stronglyMeasurable_condExp.measurable,
    integrable_condExp, ?_⟩
  have hI : Integrable (μ[f | F n] - f) μ := integrable_condExp.sub hi
  change (eLpNorm (μ[f | F n] - f) 1 μ).toReal < ε at hn
  rw [eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable] at hn
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn

end Szemeredi.Seeds
