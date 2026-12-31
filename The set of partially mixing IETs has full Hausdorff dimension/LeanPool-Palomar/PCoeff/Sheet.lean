module

public import PCoeff.CoverExponent

/-! # A sequence of countable covers of uniformly bounded cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


structure Sheet (s : Set (Space d)) (t B r : ℝ) where
  ι : Type
  [ct : Countable ι]
  U : ι → Set (Space d)
  small : ∀ i, ediam (U i) ≤ ENNReal.ofReal r
  contains : s ⊆ ⋃ i, U i
  cost : (∑' i, ediam (U i)^t) ≤ ENNReal.ofReal B

attribute [instance] Sheet.ct

theorem Sheet.dimension {B : ℝ} {f : ℕ → ℝ}
    (ht : 0 ≤ t) (hf : Tendsto f atTop (𝓝 0))
    (T : ∀ n, Sheet s t B (f n)) :
    dimH s ≤ ENNReal.ofReal t := by
  have hr : Tendsto (fun n ↦ ENNReal.ofReal (f n)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ f) atTop _
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp hf
  have h₁ := hausdorffMeasure_le_liminf_tsum t s _ hr (fun n ↦ (T n).U)
    (.of_forall fun n ↦ (T n).small) (.of_forall fun n ↦ (T n).contains)
  have hh := h₁.trans (liminf_le_of_le (a:=ENNReal.ofReal B) (h := by
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    exact hn.trans (T n).cost))
  rw [ENNReal.ofReal_eq_coe_nnreal ht]
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)

end Upper

end Radial

end PMix.Fixed
