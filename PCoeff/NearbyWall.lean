module

public import PMix.NonConcentration
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Persistence of an open lower bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Nearby
open PMix.Window BoundedContinuousFunction
variable {X ι : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (L : WalkLaw ι X)

omit [CompactSpace X] in
theorem open_floor {μ : ℕ → ProbabilityMeasure X} {a : ProbabilityMeasure X}
    (hm : Tendsto μ atTop (𝓝 a)) {G : Set X} (hg : IsOpen G)
    {c : ℝ} (hc : 0 ≤ c) (he : c < (a : Measure X).real G) :
    ∀ᶠ n in atTop, c < (μ n : Measure X).real G := by
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hm hg
  have ht := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_iff_lt_toReal hc
    (measure_ne_top _ _)).mpr he).trans_le hu)
  filter_upwards [ht] with n hn
  exact (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _)).mp hn

variable {Y : Type*} [MetricSpace Y]

omit [MeasurableSpace X] [BorelSpace X] in
theorem wall (f : Y → X → ℝ) (hf : Continuous (Function.uncurry f))
    {r : ℕ → ℝ} {y : ℕ → Y} {z : Y} (hy : Tendsto y atTop (𝓝 z))
    (hr : Tendsto r atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, {x | d < |f z x|} ⊆ {x | r n ≤ |f (y n) x|} := by
  rw [eventually_atTop]
  by_contra! h
  have hv (m : ℕ) : ∃ n ≥ m, ∃ x, d < |f z x| ∧ |f (y n) x| < r n := by
    obtain ⟨n,hn,hx⟩ := h m
    obtain ⟨x,h₁,h₂⟩ := Set.not_subset.mp hx
    exact ⟨n,hn,x,h₁,not_le.mp h₂⟩
  choose n hn x hx hs using hv
  obtain ⟨b,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq x
  have hu := (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have h₁ := ((hf.tendsto (z,b)).comp ((hy.comp hu).prodMk_nhds ht)).abs
  have h₂ := ((hf.tendsto (z,b)).comp (tendsto_const_nhds.prodMk_nhds ht)).abs
  exact hd.not_ge ((le_of_tendsto_of_tendsto' h₁ (hr.comp hu) (fun j ↦ (hs (φ j)).le))
    |>.trans' (ge_of_tendsto' h₂ (fun j ↦ (hx (φ j)).le)))

end Nearby

end PMix.Fixed
