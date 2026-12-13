module

public import Szemeredi.MomentsDrawProjection

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments


open Set ProbabilityTheory MeasurableSpace
open Szemeredi.Graph (testing testing_gen)

variable {Ω X P T : Type*} {L Y : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  [MeasurableSpace P] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
  {x : Ω → X} {parent : X → P} {sample : P × T → X}


/-! ## Resampling on an extension by a free uniform -/

variable (hY : Y ≤ mo) (hm : m ≤ mx) (hC : C ≤ mx)
  (hk : Sampler (m := C) ν τ parent sample) (hp : Measurable parent)
  (hs : Measurable sample) (hx : MeasurePreserving x μ ν)

theorem Sampler.over (h : ∀ a : H ν,
    Q hY (pull hx (Q hC a)) = pull hx (Q hm a)) (a : H ν) :
    Q ((MeasurableSpace.comap_mono hY).trans
      (measurable_fst (α := Ω) (β := T)).comap_le)
      (pull (hk.mp_at hC hp hs hx) a) =
    pull (hx.comp (measurePreserving_fst (ν := τ))) (Q hm a) := by
  have hv := measurePreserving_fst (μ := μ) (ν := τ)
  rw [← Q_tower _ hv.measurable.comap_le (MeasurableSpace.comap_mono hY),
    hk.project hC hp hs hx, ← Trace.pull_comp hv hx, pull_cond hv hY, h, Trace.pull_comp]

variable {L₀ : Type*} [MeasurableSpace L₀]
    {base : X → L₀} {U₀ : Type*} [MeasurableSpace U₀] {θ : Measure U₀}
    [IsProbabilityMeasure θ] {s₀ : L₀ × U₀ → X}
    {W : Type*} [MeasurableSpace W] {w : Ω → W} {p : Ω → L₀}

omit [MeasurableSpace L₀] [IsProbabilityMeasure θ] in
include hk hp hs hx in
theorem Sampler.given (h : ∀ a : H ν, Q hY (pull hx (Q hC a)) = pull hx (Q hm a))
    (hf : Sampler (m := m) ν θ base s₀) (he : base ∘ x =ᵐ[μ] p) :
    Samples (L := Y.comap Prod.fst) (μ.prod τ) θ (resample x parent sample)
      (p ∘ Prod.fst) s₀ := by
  have hv := measurePreserving_fst (μ := μ) (ν := τ)
  have hg := samples_of_projection ((MeasurableSpace.comap_mono hY).trans
      hv.measurable.comap_le) hm (hk.mp_at hC hp hs hx) (hx.comp hv) hf
      (hk.over hY hm hC hp hs hx h)
  intro A hA
  filter_upwards [hg A hA, hv.quasiMeasurePreserving.ae_eq_comp he] with z hz he'
  exact hz.trans (congrArg (fun r => ∫ t, A.indicator (1 : X → ℝ) (s₀ (r,t)) ∂θ) he')

theorem law_of_projection {y : Ω → X} (hy : MeasurePreserving y μ ν)
    (hw : Measurable[Y] w)
    (he : ∀ a : H ν, Q hY (pull hx a) = Q hY (pull hy a)) :
    μ.map (fun z => (w z, x z)) = μ.map (fun z => (w z, y z)) := by
  apply Measure.ext_prod
  intro A B ha hb
  have hwm := hw.mono hY le_rfl
  rw [Measure.map_apply (hwm.prodMk hx.measurable) (ha.prod hb),
    Measure.map_apply (hwm.prodMk hy.measurable) (ha.prod hb)]
  have ha' := ind_base (μ := μ) (hwm ha) (hw ha) 1
  have h : ⟪ind μ (hwm ha) 1, pull hx (ind ν hb 1)⟫ =
      ⟪ind μ (hwm ha) 1, pull hy (ind ν hb 1)⟫ := by
    rw [← Q_fix hY ha', innerQ, innerQ, he]
  rw [pull_ind, pull_ind, ind_pair, ind_pair] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

include hC hk hp hs in
theorem Sampler.duplicate (hf : Fresh hx hm hY) (hmc : m ≤ C)
    (hw : Measurable[Y] w) :
    (μ.prod τ).map (fun z => (w z.1, x z.1)) =
      (μ.prod τ).map (fun z => (w z.1, resample x parent sample z)) := by
  have hv := measurePreserving_fst (μ := μ) (ν := τ)
  have h (a : H ν) : Q hY (pull hx (Q hC a)) = pull hx (Q hm a) := by
    rw [hf, Q_tower _ _ hmc]
  refine law_of_projection ((MeasurableSpace.comap_mono hY).trans hv.measurable.comap_le)
    (hx.comp hv) (hk.mp_at hC hp hs hx) (hw.comp (comap_measurable Prod.fst)) ?_
  intro a
  rw [hk.over hY hm hC hp hs hx h, ← Trace.pull_comp hv hx, pull_cond hv hY, hf,
    Trace.pull_comp]

end Szemeredi.Moments
