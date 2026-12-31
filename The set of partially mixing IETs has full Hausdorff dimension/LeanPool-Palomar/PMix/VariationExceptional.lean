module

public import PMix.VariationStable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Ignoring a family of exceptional sets of vanishing measure -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

variable [IsFiniteMeasure ν]

theorem compare {s t u : Set X} (h : ∀ x, x ∉ u → (x ∈ s ↔ x ∈ t)) :
    |ν.real s - ν.real t| ≤ ν.real u := by
  have h₁ : s ⊆ t ∪ u := by
    intro x hx
    by_cases hu : x ∈ u
    · exact Or.inr hu
    exact Or.inl ((h x hu).mp hx)
  have h₂ : t ⊆ s ∪ u := by
    intro x hx
    by_cases hu : x ∈ u
    · exact Or.inr hu
    exact Or.inl ((h x hu).mpr hx)
  have hs := (measureReal_mono (μ := ν) h₁).trans (measureReal_union_le _ _)
  have ht := (measureReal_mono (μ := ν) h₂).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem vanishing {ι : Type*} {L : Filter ι} [IsCountablyGenerated L]
    {E : ι → Set X} (hm : ∀ i, MeasurableSet (E i))
    (he : ∀ᵐ p ∂ν, ∀ᶠ i in L, p ∉ E i) :
    Tendsto (fun i ↦ ν.real (E i)) L (𝓝 0) := by
  have h : Tendsto (fun i ↦ ∫ x, (E i).indicator (1 : X → ℝ) x ∂ν) L
      (𝓝 (∫ _ : X, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun i ↦ (measurable_one.indicator (hm i)).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ ?_) (integrable_const 1) ?_
    · by_cases hx : x ∈ E i <;> simp [hx]
    filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun i hi ↦ (indicator_of_notMem hi _).symm)
  simpa only [integral_zero,integral_indicator_one (hm _)] using h

end PMix.Variation
