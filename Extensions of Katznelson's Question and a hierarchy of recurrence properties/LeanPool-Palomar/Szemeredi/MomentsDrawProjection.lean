module

public import Szemeredi.MomentsDraw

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


/-! ## Projection and agreement for an actual draw with an independent seed -/

theorem fst_restrict {S : Set Ω} :
    (μ.prod τ).restrict (Prod.fst ⁻¹' S) = (μ.restrict S).prod τ := by
  rw [Measure.restrict_prod_eq_prod_univ, prod_univ]

theorem cond_fst {f : Ω × T → ℝ} (hf : Measurable f) (hi : Integrable f (μ.prod τ)) :
    (μ.prod τ)[f | mo.comap Prod.fst] =ᵐ[μ.prod τ]
      fun z => ∫ t, f (z.1,t) ∂τ := by
  let g (x : Ω) := ∫ t, f (x,t) ∂τ
  have hg : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hmp : MeasurePreserving Prod.fst (μ.prod τ) μ := measurePreserving_fst
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmp.measurable.comap_le hi
    (fun _ _ _ => (hi.integral_prod_left.comp_fst τ).integrableOn) ?_
    (hg.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨S, _, rfl⟩ _
  have hi' : Integrable f ((μ.restrict S).prod τ) := by
    rw [← fst_restrict]
    exact hi.restrict
  rw [fst_restrict, integral_prod _ hi']
  have h := measurePreserving_fst (μ := μ.restrict S) (ν := τ)
  change (∫ z, g z.1 ∂(μ.restrict S).prod τ) = ∫ x, g x ∂μ.restrict S
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]

variable (hm : m ≤ mx) (hk : Sampler (m := m) ν τ parent sample)
  (hp : Measurable parent) (hs : Measurable sample) (hx : MeasurePreserving x μ ν)

/-- Integrating a redraw over its independent seed is conditional
expectation on the prescribed factor of the source variable. -/
theorem Sampler.project (a : H ν) :
    Q (measurable_fst (α := Ω) (β := T)).comap_le (pull (hk.mp_at hm hp hs hx) a) =
      pull (hx.comp (measurePreserving_fst (ν := τ))) (Q hm a) := by
  let hr := hk.mp_at hm hp hs hx
  let hf := measurePreserving_fst (μ := μ) (ν := τ)
  have he : (Q hf.measurable.comap_le).comp (pull hr).toContinuousLinearMap =
      (pull (hx.comp hf)).toContinuousLinearMap.comp (Q hm) := by
    apply Szemeredi.Graph.all_generator.ext (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    intro A ha
    have hA : MeasurableSet A := ha
    let f := A.indicator (1 : X → ℝ)
    have hF : Measurable f := measurable_const.indicator hA
    have hi : (ind ν hA 1 : X → ℝ) =ᵐ[ν] f := ind_ae _ _
    have h₁ := (pull_ae hr _).trans (hr.quasiMeasurePreserving.ae_eq_comp hi)
    have h₂ := (Q_ae hm _).trans ((condExp_congr_ae hi).trans (hk A hA))
    have h₃ := (Q_ae hf.measurable.comap_le _).trans ((condExp_congr_ae h₁).trans
      (cond_fst (hF.comp hr.measurable)
        (Integrable.of_bound (hF.comp hr.measurable).aestronglyMeasurable 1
          (Eventually.of_forall fun _ => indicator_bound _))))
    apply Lp.ext
    exact h₃.trans ((pull_ae (hx.comp hf) _).trans
      ((hx.comp hf).quasiMeasurePreserving.ae_eq_comp h₂)).symm
  exact DFunLike.congr_fun he a

theorem Sampler.agree_val {a : H ν} (ha : AEStronglyMeasurable[m] a ν) :
    pull (hk.mp_at hm hp hs hx) a = pull (hx.comp (measurePreserving_fst (ν := τ))) a := by
  let hf := measurePreserving_fst (μ := μ) (ν := τ)
  have h := hk.project hm hp hs hx a
  rw [Q_fix _ ha] at h
  have hv := pull_base hf (pull hx a)
  rw [Trace.pull_comp] at hv
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, ← innerQ_of_base hf.measurable.comap_le _ hv, h,
    real_inner_self_eq_norm_sq, LinearIsometry.norm_map, LinearIsometry.norm_map]
  ring

include hm hk hp hs hx in
theorem Sampler.agree :
    m ≤ agreement (μ.prod τ) (x ∘ Prod.fst) (resample x parent sample) := by
  intro A ha
  have h₁ := hk.agree_val hm hp hs hx (ind_base (hm _ ha) ha 1)
  have h₂ := (pull_ae (hk.mp_at hm hp hs hx) _).trans
    ((hk.mp_at hm hp hs hx).quasiMeasurePreserving.ae_eq_comp (ind_ae (hm _ ha) 1))
  have h₃ := (pull_ae (hx.comp (measurePreserving_fst (ν := τ))) _).trans
    ((hx.comp (measurePreserving_fst (ν := τ))).quasiMeasurePreserving.ae_eq_comp
      (ind_ae (hm _ ha) 1))
  rw [h₁] at h₂
  filter_upwards [h₂.symm.trans h₃] with z hz
  by_cases h : x z.1 ∈ A <;> by_cases e : resample x parent sample z ∈ A <;>
    simp_all only [Function.comp_apply, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
      one_ne_zero, zero_ne_one, iff_self]

end Szemeredi.Moments
