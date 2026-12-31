module

public import PMix.BackStationary

/-! # Stationarity with only a topology on the ambient space -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Back

variable {X : Type*} [TopologicalSpace X] {z w : ℤ → X}

variable [TopologicalSpace.MetrizableSpace X]

theorem stationary_borel {K : Set X} (h : ∀ i, z i ∈ K) (hc : IsCompact K) :
    letI : MeasurableSpace (shadow z) := borel (shadow z)
    ∃ m : Measure (shadow z), IsProbabilityMeasure m ∧ MeasurePreserving (slide z) m m := by
  let : MeasurableSpace (shadow z) := borel (shadow z)
  let : BorelSpace (shadow z) := ⟨rfl⟩
  have hv := shadow_bounded h hc
  have : Nonempty (shadow z) := hv.1.to_subtype
  have : CompactSpace (shadow z) := isCompact_iff_compactSpace.mp hv.2
  obtain ⟨m,hm,_,hp⟩ := exists_measurePreserving_probabilityMeasure (slide z).continuous
  exact ⟨m,hp,hm⟩

end PMix.Back
