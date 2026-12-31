module

public import PMix.ComponentFiber

/-! # Invariance of conditional laws over invariant data -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {w : X → Y}

theorem cond_same {σ : Measure X} [IsFiniteMeasure σ] (h : σ = μ) (w : X → Y) :
    condDistrib id w σ = condDistrib id w μ := by
  subst σ
  rfl

theorem fiber_preserving (hw : Measurable w) {S : X → X}
    (h : MeasurePreserving S μ μ) (he : w ∘ S =ᵐ[μ] w) :
    ∀ᵐ x ∂μ, MeasurePreserving S (fiber μ w x) (fiber μ w x) := by
  have hh := condDistrib_map (X := w) (Y := id) (ν := μ)
    hw.aemeasurable aemeasurable_id h.measurable.aemeasurable
  rw [cond_same h.map_eq w,condDistrib_congr_right he,Measure.map_congr he] at hh
  have hi := condDistrib_comp (μ := μ) (Y := id) hw.aemeasurable
    aemeasurable_id h.measurable
  filter_upwards [ae_of_ae_map hw.aemeasurable hh,ae_of_ae_map hw.aemeasurable hi]
    with x hx hy
  refine ⟨h.measurable,?_⟩
  unfold fiber
  rw [Kernel.map_apply _ h.measurable] at hy
  exact hy.symm.trans hx.symm

end PMix.Components
