module
public import Szemeredi.GraphSource
public import Szemeredi.ArraySceneLift

/-! # Coupling the distinguished label to the incoming mark -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace MeasurableSpace
open scoped Classical

namespace Szemeredi.Graph.Suffix.Entry

open Szemeredi.Backward
open Szemeredi.Seeds.Grid (gridRef gridWit each each_meas visibleLaw scenario)
open Szemeredi.Moments.Listing (Family Record originLaw before after before_meas after_meas
  center_graphs center_outputs center_inputs)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {L : Level D μ a} {S : Selected D a p}
    (K : Hierarchy.Keys D.ref) (R : Entry L S (gridRef K) (gridWit K D.wit))
    (F : Family d (D.Times Gamma))

include L in
omit [Nonempty Y] in
theorem mark_outputs (l : Bool) :
    MeasurePreserving (each after)
      (marks K S F l : Measure (Cell (Face d) (Record Y)))
      (D.ref : Measure (Cell (Face d) Y)) := by
  have ht := (Presentation.admissible_iff.mp S.ok).2.2
  have he := center_outputs K (production D a).maps F S.q L.hierarchy D.href D.hwit ht.1 ht.2
  cases l
  · exact he.1
  · exact he.2

attribute [local instance] Seeds.Grid.countable_grid

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem label_stationary :
    ∀ᵐ z ∂(S.ref.law : Measure (Cell (Face d) Y × Cell (Face d) Y)), S.label L z.1 = S.label L z.2 := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂(S.ref.law : Measure (Cell (Face d) Y × Cell (Face d) Y)),
      S.label L z.1 ∈ natGeneratingSequence (Alphabet k) n ↔
      S.label L z.2 ∈ natGeneratingSequence (Alphabet k) n := fun n =>
    (show S.ref.agreed ((S.label L) ⁻¹' natGeneratingSequence _ n) from
      S.stationary L (measurableSet_natGeneratingSequence n)).2
  filter_upwards [ae_all_iff.mpr hn] with z hz
  apply injective_mapNatBool
  funext n
  exact decide_eq_decide.mpr (hz n)

omit [Nonempty Y] in
theorem mark_label :
    ∀ᵐ z ∂(marks K S F false : Measure (Cell (Face d) (Record Y))),
      S.label L (each before z) = S.label L (each after z) := by
  have he := (center_graphs K (production D a).maps F S.q L.hierarchy).1
  exact he.quasiMeasurePreserving.ae (label_stationary (S := S) (L := L))

theorem mark_trace :
    ∀ᵐ z ∂(marks K S F true : Measure (Cell (Face d) (Record Y))),
      S.label L (each after z) = R.trace (each before z) := by
  have he := (center_graphs K (production D a).maps F S.q L.hierarchy).2
  exact he.quasiMeasurePreserving.ae R.conclusion.value

variable {K}

def physical (l : Bool) (z : Cell (Face d) (Record Y) × unitInterval) : ShiftSpace k :=
  if l then L.diagonal.x (each before z.1)
  else R.sample.draw (S.label L (each before z.1),z.2)

def at_cell (z : Cell (Face d) Y × unitInterval) : ShiftSpace k :=
  R.sample.draw (S.label L z.1,z.2)

theorem physical_meas (l : Bool) : Measurable (physical R l) := by
  cases l
  · exact R.sample.hf.comp (((S.measurable L).comp (each_meas before_meas)).prodMap measurable_id)
  · exact L.diagonal.mp.measurable.comp ((each_meas before_meas).comp measurable_fst)

theorem at_cell_meas : Measurable (at_cell R) :=
  R.sample.hf.comp ((S.measurable L).prodMap measurable_id)

end Szemeredi.Graph.Suffix.Entry
