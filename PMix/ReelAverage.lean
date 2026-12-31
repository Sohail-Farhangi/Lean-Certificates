module

public import PMix.ReelFamily

/-! # Averaging the ergodic components gives the original law -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {m : Measure Y} [IsProbabilityMeasure m] {κ : Kernel Y X} [IsMarkovKernel κ]
    {w : X → Y} {I : Type*} {T : I → X → X} {R : ℤ → X → X}

theorem kernel_barycenter {μ : Measure X} [IsProbabilityMeasure μ]
    (H : Components.Frame μ T w R) : H.kernel ∘ₘ μ = μ := by
  have he := condDistrib_comp_map H.meas.aemeasurable (μ := μ) aemeasurable_id
  rw [Measure.map_id] at he
  refine Eq.trans ?_ he
  ext E hE
  rw [Measure.bind_apply hE H.kernel.aemeasurable,Measure.bind_apply hE
    (condDistrib id (track μ T w R) μ).aemeasurable,lintegral_map
      (Kernel.measurable_coe _ hE) H.meas]
  rfl

end Reel
end PMix.Reversal.Atlas
