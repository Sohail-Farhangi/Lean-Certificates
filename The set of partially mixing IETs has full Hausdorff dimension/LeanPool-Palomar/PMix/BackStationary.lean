module

public import PMix.BackSpace

/-! # An invariant probability supported on past subsequential limits -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Back

variable {X : Type*} [TopologicalSpace X] {z w : ℤ → X}

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]

def swap (z : ℤ → X) : ↥(shadow z) ≃ᵐ ↥(shadow z) :=
  (slide z).toMeasurableEquiv

theorem exists_stationary {K : Set X} (h : ∀ i, z i ∈ K) (hc : IsCompact K) :
    ∃ m : Measure (shadow z), IsProbabilityMeasure m ∧ MeasurePreserving (swap z) m m := by
  have hv := shadow_bounded h hc
  have : Nonempty (shadow z) := hv.1.to_subtype
  have : CompactSpace (shadow z) := isCompact_iff_compactSpace.mp hv.2
  obtain ⟨m,hm,_,hp⟩ := exists_measurePreserving_probabilityMeasure (slide z).continuous
  exact ⟨m,hp,hm⟩

end PMix.Back
