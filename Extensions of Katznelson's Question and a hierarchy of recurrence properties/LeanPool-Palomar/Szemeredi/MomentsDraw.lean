module

public import Szemeredi.MomentsTrace
public import Szemeredi.ArrayPosterior

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments


open Set ProbabilityTheory MeasurableSpace
open Szemeredi.Graph (testing testing_gen)

variable {Ω X P T : Type*} {L Y : MeasurableSpace Ω} {m : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  [MeasurableSpace P] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
  {x : Ω → X} {parent : X → P} {sample : P × T → X}


/-! ## Existence of redraw samplers for arbitrary recoverable subfields -/

theorem represents [CountablyGenerated X] (ν : Measure X) [IsProbabilityMeasure ν] (hm : m ≤ mx) :
    ∃ c : X → Finset ℕ → ℝ, Measurable[m] c ∧
      ∃ h : Measurable c, (Q h.comap_le : H ν →L[ℝ] H ν) = Q hm := by
  let A (s) := ind ν ((testing_gen X).meas (mem_range_self s)) 1
  let c (x : X) (s : Finset ℕ) := (Q_base hm (A s)).mk _ x
  have hc (s : Finset ℕ) : Measurable[m] (fun x => c x s) :=
    (Q_base hm (A s)).stronglyMeasurable_mk.measurable
  have h₀ : Measurable[m] c := by
    let _ : MeasurableSpace X := m
    exact Measurable.of_eval hc
  have h := h₀.mono hm le_rfl
  refine ⟨c, h₀, h, ?_⟩
  apply (testing_gen X).ext (μ := (⟨ν,inferInstance⟩ : ProbabilityMeasure X))
  rintro _ ⟨s, rfl⟩
  change Q h.comap_le (A s) = Q hm (A s)
  have hr : AEStronglyMeasurable[MeasurableSpace.comap c inferInstance] (Q hm (A s)) ν :=
    ⟨fun x => c x s, ((measurable_pi_apply s).comp (comap_measurable c)).stronglyMeasurable,
      (Q_base hm (A s)).ae_eq_mk⟩
  rw [← Q_tower h.comap_le hm h₀.comap_le, Q_fix _ hr]

theorem sample_over [StandardBorelSpace X] [Nonempty X] (ν : Measure X) [IsProbabilityMeasure ν]
    (hp : Measurable parent) :
    ∃ s : P × unitInterval → X, Measurable s ∧
      Sampler (m := MeasurableSpace.comap parent inferInstance) ν volume parent s := by
  obtain ⟨s, hs, he⟩ := Seeds.sample_kernel (condDistrib id parent ν)
  refine ⟨s, hs, fun A ha => ?_⟩
  have h := condDistrib_ae_eq_condExp (μ := ν) hp measurable_id ha
  filter_upwards [h] with x hx
  have ht : Measurable (fun u => s (parent x,u)) := hs.comp measurable_prodMk_left
  refine hx.symm.trans ?_
  rw [← he (parent x), ← integral_indicator_one ha,
    integral_map ht.aemeasurable (show Measurable (A.indicator (1 : X → ℝ)) from measurable_const.indicator ha).aestronglyMeasurable]

theorem sample_subfield [StandardBorelSpace X] [Nonempty X] (ν : Measure X)
    [IsProbabilityMeasure ν] (hm : m ≤ mx) :
    ∃ c : X → Finset ℕ → ℝ, Measurable[m] c ∧
      ∃ s : (Finset ℕ → ℝ) × unitInterval → X, Measurable s ∧
        Sampler (m := m) ν volume c s := by
  obtain ⟨c, hc, h, he⟩ := represents ν hm
  obtain ⟨s, hs, hk⟩ := sample_over ν h
  refine ⟨c, hc, s, hs, fun A ha => ?_⟩
  have hi : (ind ν ha 1 : X → ℝ) =ᵐ[ν] A.indicator (1 : X → ℝ) := ind_ae _ _
  refine ((Q_ae hm _).trans (condExp_congr_ae hi)).symm.trans ?_
  rw [← he]
  exact ((Q_ae h.comap_le _).trans (condExp_congr_ae hi)).trans (hk A ha)

def resample (x : Ω → X) (p : X → P) (s : P × T → X) (z : Ω × T) :=
  s (p (x z.1), z.2)

theorem resample_meas (hx : Measurable x) (hp : Measurable parent)
    (hs : Measurable sample) : Measurable (resample x parent sample) :=
  hs.comp ((hp.comp hx).prodMap measurable_id)

theorem Sampler.mp (hk : Sampler (m := m) ν τ parent sample) (hm : m ≤ mx)
    (hp : Measurable parent) (hs : Measurable sample) :
    MeasurePreserving (resample id parent sample) (ν.prod τ) ν := by
  have h := resample_meas measurable_id hp hs
  refine ⟨h, Measure.ext fun A ha => ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (Measure.map _ _).real A = ν.real A
  rw [← integral_indicator_one ha, integral_map h.aemeasurable
    (show Measurable (A.indicator (1 : X → ℝ)) from measurable_const.indicator ha).aestronglyMeasurable, ← integral_indicator_one ha]
  have hm' : Integrable (fun z => A.indicator (1 : X → ℝ) (resample id parent sample z))
      (ν.prod τ) :=
    Integrable.of_bound ((show Measurable (A.indicator (1 : X → ℝ)) from measurable_const.indicator ha).comp h).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => indicator_bound _)
  rw [integral_prod _ hm']
  simp only [resample, id_eq]
  rw [← integral_congr_ae (hk A ha), integral_condExp hm]

theorem Sampler.mp_at (hk : Sampler (m := m) ν τ parent sample) (hm : m ≤ mx)
    (hp : Measurable parent) (hs : Measurable sample) (hx : MeasurePreserving x μ ν) :
    MeasurePreserving (resample x parent sample) (μ.prod τ) ν :=
  (hk.mp hm hp hs).comp (hx.prod (MeasurePreserving.id _))

end Szemeredi.Moments
