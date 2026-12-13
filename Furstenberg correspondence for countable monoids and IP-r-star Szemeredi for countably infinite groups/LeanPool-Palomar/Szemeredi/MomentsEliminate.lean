module

public import Szemeredi.MomentsSample
public import Szemeredi.MomentsRedraw

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)


/-! ## Removing a maximal node

The other nodes may have an arbitrary joint distribution. A redraw over
the recoverable label is enough since it has the fresh conditional law given
L, and the original test agrees with its redrawn version on the output. -/

namespace Graph
attribute [local instance] Ultrafilter.mul

variable [Semigroup S] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W T P : Type*} [MeasurableSpace W] [MeasurableSpace T] [MeasurableSpace P]
  {parent : X → P} {u v : Ω → W} {sample : P × T → X} {τ : Measure T}
  [IsProbabilityMeasure τ] {hm : m ≤ mx}

include G

theorem eliminate (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {y' : Ω → X} (hy' : MeasurePreserving y' μ ν)
    (hdraw : ∀ a : H ν, Q (sup_le hL hy.measurable.comap_le) (pull hy' a) =
      pull hy (Q (factor_le hR q hm) a))
    (hpar : Measurable[m] parent) (hpar₀ : m.comap x ≤ Y)
    (hs : Measurable sample) (hk : Sampler (m := m) ν τ parent sample)
    (hu : Measurable[Y] u) (hv : Measurable[L] v)
    {f : W × X → ℝ} (hF : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B)
    (hstationary : ∀ᵐ z ∂μ, f (u z, x z) = f (v z, y z))
    (hredraw : ∀ᵐ z ∂μ, f (v z, y z) = f (v z, y' z)) :
    sampledMean τ u (parent ∘ x) sample f =ᵐ[μ] sampledMean τ v (parent ∘ y) sample f := by
  have hr (a : H ν) : Q hL (pull hy' a) =
      Q hL (pull hy (Q (factor_le hR q hm) a)) := by
    rw [← hdraw, Q_tower hL _ le_sup_left]
  have h₁ := samples_of_projection hL hm hx hx hk (G.fresh_old hf)
  have h₂ := samples_of_projection hL hm hy' hy hk
    (G.fresh_redraw hf hout hq hmul hb hy' hr)
  have hp : Measurable[L] (parent ∘ x) :=
    hpar.comp (measurable_iff_comap_le.mpr (hpar₀.trans G.retain))
  have hp' : Measurable[L] (parent ∘ y) := hpar.comp (measurable_iff_comap_le.mpr hout)
  have hc := condExp_congr_ae (m := L) (EventuallyEq.trans hstationary hredraw)
  exact (sampled_condExp hL hx.measurable (hu.mono G.retain le_rfl) hp hs h₁ hF hB).symm.trans
    (hc.trans (sampled_condExp hL hy'.measurable hv hp' hs h₂ hF hB))

end Graph
end Szemeredi.Moments
