module

public import Mathlib.Probability.Kernel.CondDistrib

/-! # Conditional laws seen from the sampled point -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {w : X → Y}

def fiber (μ : Measure X) [IsFiniteMeasure μ] (w : X → Y) (x : X) :=
  condDistrib id w μ (w x)

instance (x : X) : IsProbabilityMeasure (fiber μ w x) := by
  unfold fiber
  infer_instance

theorem fiber_ae (hw : Measurable w) {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂fiber μ w x, P y := by
  refine ae_of_ae_map (p := fun t ↦ ∀ᵐ y ∂condDistrib id w μ t, P y) hw.aemeasurable ?_
  apply Measure.ae_ae_of_ae_comp
  rw [condDistrib_comp_map hw.aemeasurable aemeasurable_id,Measure.map_id]
  exact hp

theorem fiber_eq [MeasurableEq Y] (hw : Measurable w) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂fiber μ w x, w y = w x := by
  refine ae_of_ae_map (p := fun t ↦ ∀ᵐ y ∂condDistrib id w μ t, w y = t)
    hw.aemeasurable ?_
  refine Measure.ae_ae_of_ae_compProd (p := fun z : Y × X ↦ w z.2 = z.1) ?_
  rw [compProd_map_condDistrib hw.aemeasurable aemeasurable_id]
  exact (ae_map_iff (hw.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hw.comp measurable_snd) measurable_fst)).mpr
    (Eventually.of_forall fun _ ↦ rfl)

end PMix.Components
