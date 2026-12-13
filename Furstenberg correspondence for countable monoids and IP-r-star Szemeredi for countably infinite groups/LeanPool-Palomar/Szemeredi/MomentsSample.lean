module

public import Szemeredi.MomentsGraph
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## A fresh node against arbitrary functions of the remaining nodes

Realize the conditional law by a sampler with an independent seed. Agreement
of the conditional expectations for individual face indicators determines
the entire joint law on every event of the conditioning σ-field. -/

variable {W T P : Type*} [MeasurableSpace W] [MeasurableSpace T] [MeasurableSpace P]
  {p : Ω → P} {w : Ω → W} {sample : P × T → X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]

def seeded (w : Ω → W) (p : Ω → P) (sample : P × T → X) (z : Ω × T) : W × X :=
  (w z.1, sample (p z.1, z.2))

theorem seeded_meas (hw : Measurable w) (hp : Measurable p) (hs : Measurable sample) :
    Measurable (seeded w p sample) :=
  (hw.comp measurable_fst).prodMk (hs.comp ((hp.comp measurable_fst).prodMk measurable_snd))

omit [MeasurableSpace W] in
theorem indicator_bound {A : Set W} (w : W) : ‖A.indicator (1 : W → ℝ) w‖ ≤ 1 := by
  rw [Set.indicator]
  split <;> simp

omit mx [MeasurableSpace W] in
theorem rectangle_indicator (A : Set W) (B : Set X) (w : W) (x : X) :
    (A ×ˢ B).indicator (1 : W × X → ℝ) (w, x) =
      A.indicator (fun _ => B.indicator (1 : X → ℝ) x) w := by
  by_cases hw : w ∈ A <;> by_cases hx : x ∈ B <;> simp [hw, hx]

def sampledMean (τ : Measure T) (w : Ω → W) (p : Ω → P)
    (sample : P × T → X) (f : W × X → ℝ) (z : Ω) : ℝ :=
  ∫ t, f (w z, sample (p z, t)) ∂τ

omit mo in
theorem sampled_meas (hw : Measurable[L] w) (hp : Measurable[L] p)
    (hs : Measurable sample) {f : W × X → ℝ} (hf : Measurable f) :
    StronglyMeasurable[L] (sampledMean τ w p sample f) := by
  let _ : MeasurableSpace Ω := L
  exact (hf.comp (seeded_meas hw hp hs)).stronglyMeasurable.integral_prod_right'

/-- Equality against indicators of the new face alone. -/
def Samples (μ : Measure Ω) (τ : Measure T) (x : Ω → X) (p : Ω → P) (sample : P × T → X) :
    Prop :=
  ∀ B : Set X, MeasurableSet B →
    μ[(fun z => B.indicator (1 : X → ℝ) (x z)) | L] =ᵐ[μ]
      fun z => ∫ t, B.indicator (1 : X → ℝ) (sample (p z, t)) ∂τ

theorem sampled_law (hL : L ≤ mo) (hx : Measurable x) (hw : Measurable[L] w)
    (hp : Measurable[L] p) (hs : Measurable sample)
    (h : Samples (L := L) μ τ x p sample) {E : Set Ω} (hE : MeasurableSet[L] E) :
    (μ.restrict E).map (fun z => (w z, x z)) =
      ((μ.restrict E).prod τ).map (seeded w p sample) := by
  have hw' := hw.mono hL le_rfl
  have hseed := seeded_meas hw' (hp.mono hL le_rfl) hs
  apply Measure.ext_prod
  intro A B ha hb
  let F := (A ×ˢ B).indicator (1 : W × X → ℝ)
  have hF : Measurable F := measurable_const.indicator (ha.prod hb)
  have hreal : ((μ.restrict E).map (fun z => (w z, x z))).real (A ×ˢ B) =
      (((μ.restrict E).prod τ).map (seeded w p sample)).real (A ×ˢ B) := by
    rw [← integral_indicator_one (ha.prod hb), ← integral_indicator_one (ha.prod hb),
      integral_map (hw'.prodMk hx).aemeasurable hF.aestronglyMeasurable,
      integral_map hseed.aemeasurable hF.aestronglyMeasurable,
      integral_prod (fun z => F (seeded w p sample z)) (Integrable.of_bound (hF.comp hseed).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => indicator_bound _))]
    let g (z : Ω) := B.indicator (1 : X → ℝ) (x z)
    let k (z : Ω) := ∫ t, B.indicator (1 : X → ℝ) (sample (p z, t)) ∂τ
    have h₁ (z : Ω) : F (w z, x z) = (w ⁻¹' A).indicator g z := by
      rw [show F _ = _ from rectangle_indicator A B (w z) (x z)]
      by_cases hz : w z ∈ A <;> simp [hz, g]
    have h₂ (z : Ω) : (∫ t, F (seeded w p sample (z, t)) ∂τ) =
        (w ⁻¹' A).indicator k z := by
      by_cases hz : w z ∈ A <;> simp [F, seeded, rectangle_indicator, hz, k]
    change (∫ z in E, F (w z, x z) ∂μ) =
      ∫ z in E, (∫ t, F (seeded w p sample (z, t)) ∂τ) ∂μ
    simp_rw [h₁, h₂]
    rw [setIntegral_indicator (hw' ha), setIntegral_indicator (hw' ha)]
    have hg : Integrable g μ :=
      Integrable.of_bound ((measurable_const.indicator hb).comp hx).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => indicator_bound _)
    rw [← setIntegral_condExp hL hg (hE.inter (hw ha))]
    exact setIntegral_congr_ae (hL _ (hE.inter (hw ha)))
      ((h B hb).mono fun _ hz _ => hz)
  simp only [measureReal_def] at hreal
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal hreal).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

/-- A fresh node can be integrated against any fixed bounded joint test,
including tests involving arbitrary remaining-node observations. -/
theorem sampled_condExp (hL : L ≤ mo) (hx : Measurable x) (hw : Measurable[L] w)
    (hp : Measurable[L] p) (hs : Measurable sample)
    (h : Samples (L := L) μ τ x p sample)
    {f : W × X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    μ[(fun z => f (w z, x z)) | L] =ᵐ[μ] sampledMean τ w p sample f := by
  have hw' := hw.mono hL le_rfl
  have hseed := seeded_meas hw' (hp.mono hL le_rfl) hs
  have hi (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      Integrable (fun z => f (seeded w p sample z)) (ρ.prod τ) :=
    Integrable.of_bound (hf.comp hseed).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hL
    (Integrable.of_bound (hf.comp (hw'.prodMk hx)).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _))
    (fun _ _ _ => (hi μ).integral_prod_left.integrableOn) ?_
    (sampled_meas hw hp hs hf).aestronglyMeasurable
  intro E hE _
  change (∫ z in E, ∫ t, f (seeded w p sample (z, t)) ∂τ ∂μ) = _
  rw [← integral_prod _ (hi (μ.restrict E)),
    ← integral_map hseed.aemeasurable hf.aestronglyMeasurable,
    ← sampled_law hL hx hw hp hs h hE,
    integral_map (hw'.prodMk hx).aemeasurable hf.aestronglyMeasurable]


/-- The sampler uses the prescribed conditional law over the parent field.
No regularity assumption on the remaining-node marginal occurs here. -/
def Sampler (ν : Measure X) (τ : Measure T) (parent : X → P) (sample : P × T → X) : Prop :=
  ∀ B : Set X, MeasurableSet B →
    ν[B.indicator (1 : X → ℝ) | m] =ᵐ[ν]
      fun z => ∫ t, B.indicator (1 : X → ℝ) (sample (parent z, t)) ∂τ

variable [IsProbabilityMeasure ν]

omit [MeasurableSpace P] [IsProbabilityMeasure τ] in
theorem samples_of_projection (hL : L ≤ mo) (hm : m ≤ mx)
    {y : Ω → X} (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
    {parent : X → P} (hk : Sampler (m := m) ν τ parent sample)
    (h : ∀ a : H ν, Q hL (pull hx a) = pull hy (Q hm a)) :
    Samples (L := L) μ τ x (parent ∘ y) sample := by
  intro B hb
  let a := ind ν hb 1
  have ha : (a : X → ℝ) =ᵐ[ν] B.indicator (1 : X → ℝ) := ind_ae hb _
  have h₁ := (pull_ae hx a).trans (hx.quasiMeasurePreserving.ae_eq_comp ha)
  have h₂ := (Q_ae hm a).trans ((condExp_congr_ae ha).trans (hk B hb))
  have h₃ := (condExp_congr_ae (m := L) h₁).symm.trans (Q_ae hL (pull hx a)).symm
  rw [h] at h₃
  exact h₃.trans ((pull_ae hy _).trans (hy.quasiMeasurePreserving.ae_eq_comp h₂))

end Szemeredi.Moments
