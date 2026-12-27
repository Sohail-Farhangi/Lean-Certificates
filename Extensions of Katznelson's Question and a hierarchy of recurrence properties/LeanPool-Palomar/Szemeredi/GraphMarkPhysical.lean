module
public import Szemeredi.GraphMarkOrigin

/-! # The physical row at the distinguished cell on both inputs -/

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

theorem physical_ref : MeasurePreserving
    (fun z => (each after z.1,physical R false z))
    ((marks K S F false : Measure (Cell (Face d) (Record Y))).prod Rejoin.V)
    (((D.ref : Measure (Cell (Face d) Y)).prod Rejoin.V).map (fun z => (z.1,at_cell R z))) := by
  have hp := (mark_outputs (S := S) (L := L) K F false).prod (MeasurePreserving.id Rejoin.V)
  have hm : Measurable (fun z => (z.1,at_cell R z)) :=
    measurable_fst.prodMk (at_cell_meas R)
  refine ⟨((each_meas after_meas).comp measurable_fst).prodMk (physical_meas R false),?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable]
  apply Measure.map_congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (mark_label (S := S) (L := L) K F)] with z hz
  exact Prod.ext rfl (congrArg (fun c => R.sample.draw (c,z.2)) hz)

theorem physical_wit : MeasurePreserving
    (fun z => (each after z.1,physical R true z))
    ((marks K S F true : Measure (Cell (Face d) (Record Y))).prod Rejoin.V)
    (((D.ref : Measure (Cell (Face d) Y)).prod Rejoin.V).map (fun z => (z.1,at_cell R z))) := by
  let J := limit S.q ((production D a).maps.motion.graph D.wit)
  have hw : MeasurePreserving Prod.fst (J : Measure (Cell (Face d) Y × Cell (Face d) Y))
      (D.wit : Measure (Cell (Face d) Y)) :=
    limit_fixed S.q continuous_fst ((production D a).maps.motion.input D.wit)
  have he := R.sample.entrance hw measurable_snd (S.measurable L) measurable_id
    R.conclusion.law R.conclusion.origin
  rw [show Prod.map (id : Cell (Face d) Y → _) (id : ShiftSpace k → _) = id from rfl,
    Measure.map_id] at he
  have hp : MeasurePreserving (fun z => (z.2,L.diagonal.x z.1))
      (J : Measure (Cell (Face d) Y × Cell (Face d) Y))
      (((D.ref : Measure (Cell (Face d) Y)).prod Rejoin.V).map (fun z => (z.1,at_cell R z))) :=
    ⟨measurable_snd.prodMk (L.diagonal.mp.measurable.comp measurable_fst),he⟩
  have hu := (center_graphs K (production D a).maps F S.q L.hierarchy).2
  exact hp.comp (hu.comp measurePreserving_fst)

theorem mark_physical (l : Bool) : MeasurePreserving
    (fun z => (each after z.1,physical R l z))
    ((marks K S F l : Measure (Cell (Face d) (Record Y))).prod Rejoin.V)
    (((D.ref : Measure (Cell (Face d) Y)).prod Rejoin.V).map (fun z => (z.1,at_cell R z))) := by
  cases l
  · exact physical_ref K R F
  · exact physical_wit K R F

theorem film_physical (l : Bool) : MeasurePreserving
    (fun z => (z.1.1,physical R l (z.1.2,z.2)))
    ((visibleLaw K after (marks K S F l)).prod Rejoin.V)
    (R.sample.joint (gridRef K : Measure (Replicas.space d Y)) (originLabel L S)) :=
  Seeds.Grid.scene_lift K L.hierarchy after_meas (physical_meas R l)
    (at_cell_meas R) (mark_physical K R F l)

end Szemeredi.Graph.Suffix.Entry
