module

public import PMix.TwistTwins

/-! # Passing a fixed auxiliary law through a mixture -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open ProbabilityTheory PMix.Observation
open scoped ProbabilityTheory
variable {R : X → X} {κ : Kernel X Y} [IsMarkovKernel κ]


variable {Z : Type*} [MeasurableSpace Z] {π : Measure Z} [IsProbabilityMeasure π]
  [IsProbabilityMeasure m]

theorem mixed_prod :
    π.prod (κ ∘ₘ m) = ((Kernel.const X π) ×ₖ κ) ∘ₘ m := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.prod_prod,Measure.bind_apply ht κ.aemeasurable,
    Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _),
    ← lintegral_const_mul _ (κ.measurable_coe ht)]
  simp only [Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod]

theorem mixed_ae {p : Z × Y → Prop} (hp : MeasurableSet {a | p a}) :
    (∀ᵐ a ∂π.prod (κ ∘ₘ m), p a) ↔ ∀ᵐ x ∂m, ∀ᵐ a ∂π.prod (κ x), p a := by
  rw [mixed_prod,Measure.ae_comp_iff hp]
  simp only [Kernel.prod_apply,Kernel.const_apply]

end PMix.Twist
