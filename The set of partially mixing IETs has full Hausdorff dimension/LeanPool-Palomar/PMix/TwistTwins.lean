module

public import PMix.TwistSkew
public import PMix.PhaseBook

/-! # Stationarity of two conditionally independent samples -/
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


def twins (R : X → X) (S : X → Y → Y) := skew R (fun x ↦ Prod.map (S x) (S x))

theorem twins_preserving [IsFiniteMeasure m] {S : X → Y → Y}
    (h : MeasurePreserving R m m) (hs : Measurable (Function.uncurry S))
    (hk : ∀ x, MeasurePreserving (S x) (κ x) (κ (R x))) :
    MeasurePreserving (twins R S) (m ⊗ₘ (κ ×ₖ κ)) (m ⊗ₘ (κ ×ₖ κ)) := by
  apply skew_preserving h
  · exact (hs.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hs.comp (measurable_fst.prodMk measurable_snd.snd))
  intro x
  rw [Kernel.prod_apply,Kernel.prod_apply]
  exact (hk x).prod (hk x)

theorem ae_twins [IsFiniteMeasure m] {p : X × Y × Y → Prop}
    (h : ∀ᵐ u ∂m ⊗ₘ (κ ×ₖ κ), p u) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂κ x, ∀ᵐ z ∂κ x, p (x,y,z) := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with x hx
  rw [Kernel.prod_apply] at hx
  exact Measure.ae_ae_of_ae_prod hx

end PMix.Twist
