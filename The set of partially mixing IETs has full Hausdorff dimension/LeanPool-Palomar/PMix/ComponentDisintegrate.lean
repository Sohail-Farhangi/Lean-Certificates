module

public import PMix.ComponentPreserving
public import PMix.ComponentErgodic

/-! # Ergodic conditional laws over a sufficiently rich invariant factor -/
@[expose] public section
noncomputable section
namespace PMix.Components
open PMix.Observation MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}

variable {I : Type*} {T : I → X → X}

theorem fiber_ergodic [Countable I] [MeasurableEq Y]
    (hm : ∀ i, MeasurePreserving (T i) μ μ) (hw : Measurable w)
    (hi : ∀ i, w ∘ T i =ᵐ[μ] w)
    (hr : ∀ x y, w x = w y → ∀ J, signal μ T (test X J) x = signal μ T (test X J) y) :
    ∀ᵐ x ∂μ, (∀ i, MeasurePreserving (T i) (fiber μ w x) (fiber μ w x)) ∧
      ErgodicLaw T (fiber μ w x) := by
  have hs := fun J ↦ signal_ae (μ := μ) (fun i ↦ (hm i).measurable) (test_meas J)
  filter_upwards [ae_all_iff.mpr fun i ↦ fiber_preserving hw (hm i) (hi i),
    fiber_eq hw, fiber_ae hw (ae_all_iff.mpr hs)] with x hx he hf
  refine ⟨hx,ergodic_of_signals (μ := μ) hx fun J ↦ ⟨signal μ T (test X J) x,?_⟩⟩
  filter_upwards [he,hf] with y hy ht
  rw [hr x y hy.symm J]
  exact ht J

end PMix.Components
