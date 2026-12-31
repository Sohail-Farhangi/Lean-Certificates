module

public import PMix.VariationBound

/-! # Uniform set bounds for a translated density -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

/-- Uniform over the test sets: the set may depend on the time. -/
def Stable (ν : Measure X) (f : ℝ → X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0:ℝ), ∀ s : Set X, MeasurableSet s →
    |ν.real (f t ⁻¹' s) - ν.real s| < ε

variable [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [IsFiniteMeasure ν] [SigmaFinite m] [m.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure m]

theorem stable_of_ac (h : ν ≪ m) {f : ℝ → C(X,X)}
    (hf : ContinuousAt f 0) (hp : ∀ t, MeasurePreserving (f t) m m)
    (hz : ⇑(f 0) = id) :
    Stable ν (fun t ↦ f t) := by
  intro ε hε
  have hc : Tendsto (fun _ : ℝ ↦ density ν m) (𝓝 (0:ℝ)) (𝓝 (density ν m)) := tendsto_const_nhds
  have ht := hc.compMeasurePreservingLp hf hp (hp 0) ENNReal.one_ne_top
  have he : Lp.compMeasurePreserving (f 0) (hp 0) (density ν m) = density ν m := by
    ext1
    apply (Lp.coeFn_compMeasurePreserving _ _).trans
    rw [hz,Function.comp_id]
  rw [he] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with t hlt s hs
  exact (preimage_bound h (hp t) hs).trans_lt ((dist_comm _ _).trans_lt hlt)

end PMix.Variation
