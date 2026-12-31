module

public import PMix.ObservationVisit
public import PMix.PhaseBook

/-! # Recurrence of an observation in a second-countable target -/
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


theorem visit_cluster [TopologicalSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    [IsFiniteMeasure m] (h : MeasurePreserving R m m) {f : X → Y} (hf : Measurable f) :
    ∀ᵐ x ∂m, MapClusterPt (f x) atTop (fun j : ℕ ↦ f (R^[j] x)) := by
  obtain ⟨s,hs,_,hb⟩ := TopologicalSpace.exists_countable_basis Y
  have : Countable s := hs.to_subtype
  have ha (a : s) := visit h ((hb.isOpen a.property).measurableSet.preimage hf)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  rw [mapClusterPt_iff_frequently]
  intro E hE
  obtain ⟨a,h₀,h₁,h₂⟩ := hb.mem_nhds_iff.mp hE
  exact (hx ⟨a,h₀⟩ h₁).mono fun _ hn ↦ h₂ hn

end PMix.Twist
