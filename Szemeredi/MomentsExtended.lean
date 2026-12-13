module

public import Szemeredi.MomentsDuplicate

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments


open Set ProbabilityTheory MeasurableSpace
open Szemeredi.Graph (testing testing_gen)

variable {Ω X P T : Type*} {L Y K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  [MeasurableSpace P] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
  {x : Ω → X} {parent : X → P} {sample : P × T → X}


namespace Graph
attribute [local instance] Ultrafilter.mul

variable {S : Type*} [Semigroup S] {y : Ω → X} {R : S → X → X} {q : Ultrafilter S}
  {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

include G

/-- The entire parent tuple need only be visible modulo a null set.
This form is useful with the raw (uncompleted) coordinate σ-fields. -/
theorem recoverable_visible (hpar : Measurable parent)
    {p : Ω → P} (hp : Measurable[L] p) (heq : parent ∘ y =ᵐ[μ] p)
    (hf : Fresh hx hpar.comap_le hY) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hpar.comap_le)
    {e : H ν} (he : Recoverable (m := MeasurableSpace.comap parent inferInstance) hR q e) :
    Q hL (pull hy e) = pull hy (Q hpar.comap_le e) := by
  have hm := hpar.comap_le
  have h := G.separate (pull hy e) (pull hy (Q hpar.comap_le e)) (by
    intro t ht
    have h₁ := (G.limit_new t ht e).sub (G.limit_new t ht (Q hpar.comap_le e))
    have h₂ := (recoverable_commutes hm hR q hq hmul hb he).mul_const
      (t.bound * ‖unitVec μ‖)
    rw [zero_mul] at h₂
    have h₃ : Tendsto (fun s => ⟪pull hx (U (hR s) e), t.old s⟫ -
        ⟪pull hx (U (hR s) (Q hpar.comap_le e)), t.old s⟫) q (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h₂
      rw [sub_zero, ← innerQ_of_base hY _ (G.other t ht s), hf, ← inner_sub_left,
        ← map_sub, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(pull hx).norm_map]
      exact mul_le_mul_of_nonneg_left (bdd_norm (t.oldBound s)) (norm_nonneg _)
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₃))
  have hv : MeasurePreserving parent ν (ν.map parent) := ⟨hpar, rfl⟩
  obtain ⟨a, ha⟩ := pull_exists hv (Q_base hm e)
  have hz : AEStronglyMeasurable[L] (pull hy (Q hm e)) μ := by
    rw [← ha, Trace.pull_comp]
    exact ⟨a ∘ p, (Lp.stronglyMeasurable a).comp_measurable hp,
      (pull_ae (hv.comp hy) a).trans (heq.mono fun _ hz => congrArg a hz)⟩
  rw [Q_fix hL hz] at h
  exact h


variable {P' T' W : Type*} [MeasurableSpace P'] [MeasurableSpace T'] [MeasurableSpace W]
  {τ' : Measure T'} [IsProbabilityMeasure τ']
  {c : X → P'} {redraw : P' × T' → X} {u v : Ω → W} {p p' : Ω → P}

/-- Eliminate on the true graph after adjoining one independent draw over
the recoverable factor. Both parent tuples may agree with the lower-node
projections only almost surely. -/
theorem eliminate_extended
    (hpar : Measurable parent) (hp : Measurable[L] p) (hp' : Measurable[L] p')
    (ho : parent ∘ x =ᵐ[μ] p) (hn : parent ∘ y =ᵐ[μ] p')
    (hf : Fresh hx hpar.comap_le hY) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hpar.comap_le)
    (hs : Measurable sample)
    (hk : Sampler (m := MeasurableSpace.comap parent inferInstance) ν τ parent sample)
    (hc : Measurable c) (hr : Measurable redraw)
    (hd : Sampler (m := factor hR q hpar.comap_le) ν τ' c redraw)
    (hu : Measurable[L] u) (hv : Measurable[L] v)
    {F : W × X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B)
    (hstat : ∀ᵐ z ∂μ, F (u z, x z) = F (v z, y z))
    (hdraw : ∀ᵐ z ∂μ.prod τ', F (v z.1,y z.1) = F (v z.1, resample y c redraw z)) :
    sampledMean τ u p sample F =ᵐ[μ] sampledMean τ v p' sample F := by
  have hfst := measurePreserving_fst (μ := μ) (ν := τ')
  have hl := (MeasurableSpace.comap_mono hL).trans hfst.measurable.comap_le
  have hm := hpar.comap_le
  have hC := factor_le hR q hm
  have h₀ (a : H ν) : Q hL (pull hy (Q hC a)) = pull hy (Q hm a) := by
    have he : Recoverable (m := MeasurableSpace.comap parent inferInstance) hR q (Q hC a) :=
      (recoverable_iff hR q hm _).mpr (mem_lpMeas_iff_aestronglyMeasurable.mpr (Q_base _ _))
    rw [G.recoverable_visible hpar hp' hn hf hq hmul hb he, Q_tower hm _ (base_le_factor hR q hm)]
  have h₁ : Samples (L := L.comap Prod.fst) (μ.prod τ') τ (x ∘ Prod.fst)
      (p ∘ Prod.fst) sample := by
    have he (a : H ν) : Q hl (pull (hx.comp hfst) a) =
        pull (hx.comp hfst) (Q hm a) := by
      rw [← Trace.pull_comp hfst hx, pull_cond hfst hL, G.fresh_old hf, Trace.pull_comp]
    have hi := samples_of_projection hl hm (hx.comp hfst) (hx.comp hfst) hk he
    intro A hA
    filter_upwards [hi A hA, hfst.quasiMeasurePreserving.ae_eq_comp ho] with z hz hz'
    exact hz.trans (congrArg (fun a => ∫ t, A.indicator (1 : X → ℝ) (sample (a,t)) ∂τ) hz')
  have h₂ := hd.given hL hm hC hc hr hy h₀ hk hn
  have he := (hfst.quasiMeasurePreserving.ae hstat).and hdraw
  have heq : (fun z : Ω × T' => F (u z.1,x z.1)) =ᵐ[μ.prod τ']
      (fun z => F (v z.1, resample y c redraw z)) := he.mono fun _ hz => hz.1.trans hz.2
  have h := (sampled_condExp hl (hx.comp hfst).measurable (hu.comp (comap_measurable _))
    (hp.comp (comap_measurable _)) hs h₁ hF hB).symm.trans
      ((condExp_congr_ae heq).trans (sampled_condExp hl (resample_meas hy.measurable hc hr)
        (hv.comp (comap_measurable _)) (hp'.comp (comap_measurable _)) hs h₂ hF hB))
  have hme := measurableSet_eq_fun (sampled_meas (τ := τ) (hu.mono hL le_rfl)
    (hp.mono hL le_rfl) hs hF).measurable
      (sampled_meas (τ := τ) (hv.mono hL le_rfl) (hp'.mono hL le_rfl) hs hF).measurable
  exact hfst.map_eq ▸ (ae_map_iff hfst.measurable.aemeasurable hme).mpr h

end Graph
end Szemeredi.Moments
