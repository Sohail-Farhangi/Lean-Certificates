module

public import PMix.ComponentEnergy

/-! # Near minimality persists under pullback -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable {n : ℕ}

theorem Near.prev (h : Near μ T A (n+1) f) : Near μ T A n f := by
  refine ⟨h.avg,h.low.trans ?_⟩
  unfold toll
  rw [pow_succ _ n]
  nlinarith [sq_nonneg ((1 / 2 : ℝ)^n)]

theorem Near.pull (h : Near μ T A n f) (hm : ∀ i, MeasurePreserving (T i) μ μ)
    (ha : MeasurableSet A) (j : I) : Near μ T A n (f ∘ T j) := by
  refine ⟨h.avg.pull j,?_⟩
  have he : energy μ (f ∘ T j) = energy μ f := by
    have hs : Measurable (fun x ↦ (f x)^2) :=
      (h.avg.meas (fun i ↦ (hm i).measurable) ha).pow_const _
    have ht := integral_map (μ := μ) (hm j).measurable.aemeasurable hs.aestronglyMeasurable
    rw [(hm j).map_eq] at ht
    exact ht.symm
  rw [he]
  exact h.low

end PMix.Components
