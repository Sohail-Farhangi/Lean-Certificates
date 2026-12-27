module
public import Revision.ZMPFollow
public import Revision.ZMPAction

/-! An injective bounded transform reduces detection to bounded quiet functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
theorem resolve_real (h : ∀ x : B P.μ, Quiet V P x.vec → onAlg P (b 1) x = x) :
    Resolves V P := by
  intro x hx
  let u : P.X → ℝ := fun z => Real.arctan (x z)
  have hm : Measurable u := Real.continuous_arctan.measurable.comp (Lp.stronglyMeasurable x).measurable
  have hb : ∃ c : ℝ, ∀ a, ‖u a‖ ≤ c := by
    refine ⟨Real.pi/2,fun a => ?_⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  let y := B.make P.μ u hm hb
  have hy : y.rep =ᵐ[P.μ] u := B.make_rep
  have hf : Follows V P u := by
    intro n hn f ht
    obtain ⟨ψ,hψ⟩ := observed_quiet EventuallyEq.rfl hx n hn f ht
    exact ⟨ψ,hψ.mono fun z hz => (Real.continuous_arctan.tendsto _).comp hz⟩
  have he := along (b 1) y
  rw [h y (follows_quiet (y.ae.trans hy) hm hb hf)] at he
  have h₁ := he.trans (hy.comp_tendsto (P.mp _).quasiMeasurePreserving.tendsto_ae)
  apply Lp.ext
  refine (P.u_ae (b 1) x).trans ?_
  filter_upwards [h₁,hy] with z hz ht
  exact Real.arctan_strictMono.injective (hz.symm.trans ht)
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
