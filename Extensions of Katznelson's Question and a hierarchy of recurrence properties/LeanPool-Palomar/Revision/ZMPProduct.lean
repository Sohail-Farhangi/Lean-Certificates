module
public import Revision.ZMPFollow
public import Revision.ZMPAction

/-! Quiet bounded functions are closed under products and all commuting translates. -/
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
variable {Y : Base (B.state P.μ)} {H : Acts (B P.μ)} {x y : B P.μ}
theorem quiet_mul (hx : Quiet V P x.vec) (hy : Quiet V P y.vec) : Quiet V P (x*y).vec := by
  obtain ⟨c,hc⟩ := x.bound
  obtain ⟨d,hd⟩ := y.bound
  apply follows_quiet ((x*y).ae.trans (x.mul y)) (x.meas.mul y.meas)
    ⟨c*d,fun t => (norm_mul_le _ _).trans (mul_le_mul (hc _) (hd _) (norm_nonneg _)
      ((norm_nonneg _).trans (hc t)))⟩
  intro n hn f hf
  obtain ⟨ψ,hψ,ht⟩ := (tendstoInMeasure_of_tendsto_Lp ((hx n hn).comp hf)).exists_seq_tendsto_ae
  obtain ⟨θ,hθ',hθ⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hy n hn).comp (hf.comp hψ.tendsto_atTop))).exists_seq_tendsto_ae
  -- Choose both subsequences strictly increasing before taking products.
  have he (i : ℕ) := (P.u_ae (b (n (f (ψ i)))) x.vec).trans
    (x.ae.comp_tendsto (P.mp _).quasiMeasurePreserving.tendsto_ae)
  have he' (i : ℕ) := (P.u_ae (b (n (f (ψ (θ i))))) y.vec).trans
    (y.ae.comp_tendsto (P.mp _).quasiMeasurePreserving.tendsto_ae)
  refine ⟨ψ ∘ θ,?_⟩
  filter_upwards [ht,hθ,x.ae,y.ae,ae_all_iff.mpr he,ae_all_iff.mpr he'] with z ha hb hc hd he hf'
  rw [hc] at ha
  rw [hd] at hb
  exact ((ha.comp hθ'.tendsto_atTop).mul hb).congr (fun i => congrArg₂ (· * ·) (he (θ i)) (hf' i))

theorem quiet_shift (hx : Quiet V P x.vec) (a : Pair) : Quiet V P (onAlg P a x).vec := by
  rw [toU]
  intro n hn
  refine ((P.U a).continuous.continuousAt.tendsto.comp (hx n hn)).congr ?_
  intro i
  simp only [Function.comp_apply,← P.u_add,add_comm a]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
