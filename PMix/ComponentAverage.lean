module

public import PMix.ObservationTest

/-! # Binary orbit averages on a countably generated probability space -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

/-- A finite expression built by taking arithmetic means and pulling back.
The same expression works in every invariant measure. -/
inductive Average (T : I → X → X) (A : Set X) : (X → ℝ) → Prop
  | seed : Average T A (A.indicator (fun _ ↦ (1:ℝ)))
  | pull {f : X → ℝ} : Average T A f → ∀ i, Average T A (f ∘ T i)
  | half {f g : X → ℝ} : Average T A f → Average T A g → Average T A (fun x ↦ (f x + g x)/2)

theorem Average.meas (h : Average T A f) (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    Measurable f := by
  induction h with
  | seed => exact measurable_const.indicator ha
  | pull _ i ih => exact ih.comp (hm i)
  | half _ _ ih ig => exact (ih.add ig).div_const _

omit [MeasurableSpace X] in
theorem Average.bounds (h : Average T A f) (x : X) : f x ∈ Icc (0:ℝ) 1 := by
  induction h generalizing x with
  | seed => by_cases hx : x ∈ A <;> simp [hx]
  | pull _ _ ih => exact ih _
  | half _ _ ih ig =>
    obtain ⟨hu,hv⟩ := ih x
    obtain ⟨hw,hz⟩ := ig x
    constructor <;> linarith

theorem Average.integrable [IsFiniteMeasure μ] (h : Average T A f)
    (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' (h.meas hm ha).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (h.bounds x).1]; exact (h.bounds x).2)

end PMix.Components
