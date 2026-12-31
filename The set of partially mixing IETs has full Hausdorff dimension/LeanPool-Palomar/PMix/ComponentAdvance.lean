module

public import PMix.ComponentPreserving
public import PMix.ComponentRelabel

/-! # Transport between conditional measures over successive states -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {w : X → Y}

theorem fiber_advance (hw : Measurable w) {S : X → X}
    (h : MeasurePreserving S μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving S (fiber μ (w ∘ S) x) (fiber μ w (S x)) := by
  have hh := condDistrib_map (X := w) (Y := id) (ν := μ)
    hw.aemeasurable aemeasurable_id h.measurable.aemeasurable
  rw [cond_same h.map_eq w] at hh
  have hh' := (hw.comp h.measurable).aemeasurable (μ := μ)
  have hi := condDistrib_comp (μ := μ) (Y := id) hh'
    aemeasurable_id h.measurable
  filter_upwards [ae_of_ae_map hh' hh,ae_of_ae_map hh' hi] with x hx hy
  refine ⟨h.measurable,?_⟩
  rw [Kernel.map_apply _ h.measurable] at hy
  exact hy.symm.trans hx.symm

theorem fiber_forward (hw : Measurable w) {S : X → X}
    (h : MeasurePreserving S μ μ) {D : Y → Y} (hd : MeasurableEmbedding D)
    (he : w ∘ S =ᵐ[μ] D ∘ w) :
    ∀ᵐ x ∂μ, MeasurePreserving S (fiber μ w x) (fiber μ w (S x)) := by
  have hr : fiber μ (w ∘ S) =ᵐ[μ] fiber μ (D ∘ w) := by
    filter_upwards [he] with x hx
    unfold fiber
    rw [condDistrib_congr_right he,hx]
  filter_upwards [fiber_advance hw h,hr.trans (fiber_relabel hw hd)] with x hx heq
  rw [← heq]
  exact hx

end PMix.Components
