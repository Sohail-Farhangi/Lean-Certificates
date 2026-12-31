module

public import PMix.WalkDrift

/-! # Weak limits under a vanishing mixture -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Nearby
open PMix.Window BoundedContinuousFunction
variable {X ι : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (L : WalkLaw ι X)

def Blend (ρ : ℝ) (μ ν : ProbabilityMeasure X) : Prop :=
  ∀ f : X →ᵇ ℝ, (∫ z, f z ∂μ) =
    (1-ρ) * (∫ z, L.op f z ∂μ) + ρ * (∫ z, f z ∂ν)

theorem limit {μ ν : ℕ → ProbabilityMeasure X} {a b : ProbabilityMeasure X}
    {ρ : ℕ → ℝ} (hm : Tendsto μ atTop (𝓝 a)) (hn : Tendsto ν atTop (𝓝 b))
    (hr : Tendsto ρ atTop (𝓝 0)) (he : ∀ n, Blend L (ρ n) (μ n) (ν n)) :
    L.push a = a := by
  apply L.stationary
  intro f
  have hc (g : X →ᵇ ℝ) : Continuous (fun τ : ProbabilityMeasure X ↦ ∫ z, g z ∂τ) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have ht := ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hr).mul
    (((hc (L.op f)).tendsto a).comp hm)).add (hr.mul (((hc f).tendsto b).comp hn))
  rw [sub_zero,one_mul,zero_mul,add_zero] at ht
  exact tendsto_nhds_unique ht ((((hc f).tendsto a).comp hm).congr (fun n ↦ he n f))

end Nearby

end PMix.Fixed
