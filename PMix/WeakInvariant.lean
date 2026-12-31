module

public import PMix.WeakPush

/-! # Invariance under a limit of transformations -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

variable [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {M : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    {T : ℕ → X → X} {S : X → X}

theorem invariant (ht : Tendsto M atTop (𝓝 m))
    (hf : ∀ j, MeasurePreserving (T j) (M j) (M j)) (hg : Measurable S)
    (h : ∀ᵐ x ∂(m : Measure X), Approaches T S x) : MeasurePreserving S m m := by
  have hr : MeasurePreserving S m (m.map S) := ⟨hg,rfl⟩
  have hl := push ht hf hr h
  exact ⟨hg,congrArg (fun ρ : ProbabilityMeasure X ↦ (ρ : Measure X))
    (tendsto_nhds_unique hl ht)⟩

end PMix.Weak
