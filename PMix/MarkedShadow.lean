module

public import PMix.MarkedChoice
public import PMix.MarkedMetric

/-! # A good marked law in the past limit of each geometric history -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem choose_shadow (hz : z ∈ actual U ω M) (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) :
    ∃ w ∈ shadow z, Clear A w := by
  let Y := ↥(shadow z)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hc := shadow_bounded (film_in A hz) (box_compact A)
  have : Nonempty Y := hc.1.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hc.2
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Picture) := inferInstance
  have : TopologicalSpace.MetrizableSpace U.Screen := inferInstance
  have : TopologicalSpace.MetrizableSpace (Book (n+2)) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (Book (n+2))) := inferInstance
  have : TopologicalSpace.MetrizableSpace Y :=
    marked_metric (X:=U.Screen) (ι:=ι) (unitLaw.map (record (0:Row (n+2)))) z
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have : SecondCountableTopology Y := inferInstance
  have : CompleteSpace Y := inferInstance
  have : PolishSpace Y := inferInstance
  have : StandardBorelSpace Y := inferInstance
  let P : Play U ω M Y := {
    step := (slide z).toMeasurableEquiv
    run := Subtype.val
    cont := continuous_subtype_val
    real := fun y ↦ actual_shadow hz y.property
    shift := fun _ ↦ rfl }
  obtain ⟨m,h,_,hm⟩ := exists_measurePreserving_probabilityMeasure (slide z).continuous
  obtain ⟨y,hy⟩ := P.choose A (m:=m) hd h
  exact ⟨y.val,y.property,hy⟩

end Marked
end PMix.Reversal.Atlas
