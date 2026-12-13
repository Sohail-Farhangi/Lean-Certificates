module

public import Szemeredi.MomentsEntrance
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)


open Szemeredi.Graph (Hilb Motion)
variable {Ω Ω' X Y Z : Type*}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y] [mz : MeasurableSpace Z]
  {μ : Measure Ω} {π : Measure Ω'} {τ ρ : ProbabilityMeasure X}
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y}
  {D d : X → Z}


open ProbabilityTheory
open Szemeredi.Graph (testing testing_gen)

/-! ## Equality of regular conditional probabilities

The countable test family gives one common null set for all measurable
events of the output. This identifies conditional distributions as
kernels almost everywhere on the law of the entire origin input W. -/

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

theorem compare_kernels [StandardBorelSpace Y] [Nonempty Y]
    {F : Ω' → Z} (hw : Measurable W) (hf : Measurable F) (hd : Measurable d)
    (ha : Measurable A) (hb : Measurable B) (hm : μ.map (d ∘ W) = π.map F)
    (he : ∀ S : Set Y, MeasurableSet S → ∃ k : Z → ℝ, Measurable k ∧
      π[(A ⁻¹' S).indicator (1 : Ω' → ℝ) | mz.comap F] =ᵐ[π] k ∘ F ∧
      μ[(B ⁻¹' S).indicator (1 : Ω → ℝ) | mx.comap W] =ᵐ[μ] k ∘ d ∘ W) :
    condDistrib B W μ =ᵐ[μ.map W] (condDistrib A F π) ∘ d := by
  have h (S : Set Y) (hs : MeasurableSet S) :
      ∀ᵐ w ∂μ.map W, condDistrib B W μ w S = condDistrib A F π (d w) S := by
    obtain ⟨k, hk, h₁, h₂⟩ := he S hs
    have h₃ : MeasurableSet {z | (condDistrib A F π z).real S = k z} :=
      measurableSet_eq_fun (Kernel.measurable_coe _ hs).ennreal_toReal hk
    have h₄ : ∀ᵐ t ∂μ, (condDistrib A F π (d (W t))).real S = k (d (W t)) :=
      (ae_map_iff (hd.comp hw).aemeasurable h₃).mp
        (hm.symm ▸ (ae_map_iff hf.aemeasurable h₃).mpr
          ((condDistrib_ae_eq_condExp hf ha hs).trans h₁))
    have h₅ : MeasurableSet {w | condDistrib B W μ w S = condDistrib A F π (d w) S} :=
      measurableSet_eq_fun (Kernel.measurable_coe _ hs) ((Kernel.measurable_coe _ hs).comp hd)
    apply (ae_map_iff hw.aemeasurable h₅).mpr
    filter_upwards [h₄, (condDistrib_ae_eq_condExp hw hb hs).trans h₂] with t ht ht'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (ht'.trans ht.symm)
  have h₀ (s : Finset ℕ) := h (testing Y s) ((testing_gen Y).meas (mem_range_self s))
  filter_upwards [ae_all_iff.mpr h₀] with w hw'
  apply ext_of_generate_finite _ (testing_gen Y).generate (testing_gen Y).pi
  · rintro _ ⟨s, rfl⟩
    exact hw' s
  · simp

variable {J : Joining τ ρ} (hw : MeasurePreserving W μ (τ : Measure X))
  (hv : MeasurePreserving V μ (ρ : Measure X))
  (hj : MeasurePreserving (fun z => (W z, V z)) μ (J.law : Measure (X × X)))
  (hD : Measurable D) (hd : Measurable d) (ht : D ∘ V =ᵐ[μ] d ∘ W)

omit [IsProbabilityMeasure μ] in
include ht hD hv in
theorem trace_law : μ.map (d ∘ W) = (ρ : Measure X).map D := by
  rw [Measure.map_congr ht.symm, ← Measure.map_map hD hv.measurable, hv.map_eq]

include hw hv hj ht hd in
theorem entrance [StandardBorelSpace X] [Nonempty X] (hp : projects J hD) :
    condDistrib V W μ =ᵐ[(τ : Measure X)] (condDistrib id D (ρ : Measure X)) ∘ d := by
  have h := compare_kernels hw.measurable hD hd measurable_id hv.measurable
    (trace_law hv hD ht) (fun _ hs => entrance_moment hw hv hj hD hd ht hp hs)
  rwa [hw.map_eq] at h

include hw hv hj ht hd in
theorem punctured_entrance [StandardBorelSpace Y] [Nonempty Y]
    (hu : MeasurePreserving U π (ρ : Measure X)) (ha : Measurable A) (hb : Measurable B)
    (hp : projects J hD)
    (hm : ∀ S : Set Y, ∀ hs : MeasurableSet S, Moment hw.measurable hv hu ha hb hs) :
    condDistrib B W μ =ᵐ[(τ : Measure X)] (condDistrib A (D ∘ U) π) ∘ d := by
  have he : μ.map (d ∘ W) = π.map (D ∘ U) := by
    rw [trace_law hv hD ht, ← Measure.map_map hD hu.measurable, hu.map_eq]
  have h := compare_kernels hw.measurable (hD.comp hu.measurable) hd ha hb he
    (fun S hs => punctured_moment hw hv hj hD hd ht hu hp (hm S hs))
  rwa [hw.map_eq] at h

end Szemeredi.Moments.Trace
