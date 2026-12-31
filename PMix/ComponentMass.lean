module

public import PMix.ComponentAverage

/-! # Mass of an event is preserved in every invariant law -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsFiniteMeasure μ]
theorem Average.integral (h : Average T A f)
    (hm : ∀ i, MeasurePreserving (T i) μ μ) (ha : MeasurableSet A) :
    ∫ x, f x ∂μ = μ.real A := by
  have ht i := (hm i).measurable
  induction h with
  | seed => exact integral_indicator_one ha
  | @pull f hf i ih =>
    change (∫ x, f (T i x) ∂μ) = _
    rw [← integral_map (ht i).aemeasurable (hf.meas ht ha).aestronglyMeasurable,
      (hm i).map_eq,ih]
  | half hf hg ih ig =>
    rw [integral_div,integral_add (hf.integrable ht ha) (hg.integrable ht ha),ih,ig]
    ring

end PMix.Components
