module

public import PMix.ComponentFiber
public import PMix.ObservationTest

/-! # Invariance of conditional law under injective relabelling -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {w : X → Y}

theorem fiber_relabel (hw : Measurable w) {Z : Type*} [MeasurableSpace Z]
    {D : Y → Z} (hd : MeasurableEmbedding D) :
    fiber μ (D ∘ w) =ᵐ[μ] fiber μ w := by
  have he : MeasurableSpace.comap (D ∘ w) ‹MeasurableSpace Z› =
      MeasurableSpace.comap w ‹MeasurableSpace Y› := by
    rw [← MeasurableSpace.comap_comp,hd.comap_eq]
  have h (J : Finset ℕ) : ∀ᵐ x ∂μ, (fiber μ (D ∘ w) x).real (Observation.test X J) =
      (fiber μ w x).real (Observation.test X J) := by
    have h₁ := condDistrib_ae_eq_condExp (μ := μ) (hd.measurable.comp hw)
      measurable_id (Observation.test_meas J)
    have h₂ := condDistrib_ae_eq_condExp (μ := μ) hw measurable_id (Observation.test_meas J)
    rw [he] at h₁
    exact h₁.trans h₂.symm
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Observation.test_ext hx

end PMix.Components
