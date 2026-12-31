module

public import PMix.ReelPinned
public import PMix.ObservationVisit

/-! # An invariant law on a bundle of independent conditional samples -/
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


def skew (R : X → X) (S : X → Y → Y) (p : X × Y) := (R p.1, S p.1 p.2)

theorem skew_preserving [SFinite m] {S : X → Y → Y}
    (h : MeasurePreserving R m m) (hs : Measurable (Function.uncurry S))
    (hk : ∀ x, MeasurePreserving (S x) (κ x) (κ (R x))) :
    MeasurePreserving (skew R S) (m ⊗ₘ κ) (m ⊗ₘ κ) := by
  have hu : Measurable (skew R S) := (h.measurable.comp measurable_fst).prodMk hs
  refine ⟨hu,?_⟩
  ext E he
  rw [Measure.map_apply hu he,Measure.compProd_apply (hu he),Measure.compProd_apply he]
  calc
    _ = ∫⁻ x, κ (R x) (Prod.mk (R x) ⁻¹' E) ∂m := by
      exact lintegral_congr fun x ↦ (hk x).measure_preimage (s:=Prod.mk (R x) ⁻¹' E)
        (he.preimage measurable_prodMk_left).nullMeasurableSet
    _ = _ := by
      rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left he) h.measurable,h.map_eq]

end PMix.Twist
