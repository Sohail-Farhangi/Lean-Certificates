module
public import Mathlib.Probability.Kernel.Representation

/-! # Uniform sampling of standard Borel kernels -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace Szemeredi.Seeds

/-- Measurable sampling map in the product-space convention used for
the replicated hierarchy. This is the uncurried form of Mathlib's
kernel representation theorem. -/
theorem sample_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ f : X × unitInterval → Y, Measurable f ∧
      ∀ x, Measure.map (fun u => f (x,u)) (volume : Measure unitInterval) = K x := by
  obtain ⟨f,hf,he⟩ := K.exists_measurable_map_eq_unitInterval
  exact ⟨Function.uncurry f,hf,he⟩

end Szemeredi.Seeds
