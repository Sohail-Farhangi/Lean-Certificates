module

public import PMix.ComponentDecomposition

/-! # The component kernel, as a measurable family on the original space -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter
open ProbabilityTheory PMix.Observation
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
namespace Frame
variable (H : Frame μ T w R)

def kernel : Kernel X X :=
  (condDistrib id (track μ T w R) μ).comap _ H.meas

instance : IsMarkovKernel H.kernel := by
  unfold kernel
  infer_instance

theorem keeps {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂H.kernel x, P y := fiber_ae H.meas h

variable [Countable I] [MeasurableEq Y]

theorem split :
    ∀ᵐ x ∂μ, (∀ i, MeasurePreserving (T i) (H.kernel x) (H.kernel x)) ∧
      ErgodicLaw T (H.kernel x) ∧ (∀ᵐ y ∂H.kernel x, w y = w x) ∧
        MeasurePreserving (R 1) (H.kernel x) (H.kernel (R 1 x)) :=
  H.decompose

end Frame
end PMix.Components
