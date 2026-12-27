module
public import Szemeredi.MomentsOrigin

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi Obs readBit Lists)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le
  Noise noise Full roll gridRef rename rename_cell proper independent_fields)
open Szemeredi.Graph.Hierarchy (Keys Aux)

variable {d : ℕ} {S X : Type}

open Szemeredi.Seeds.Table (event event_meas)
open Szemeredi.Seeds.Grid (roll_local roll_meas roll_equivariant gridRef_mp)
open Szemeredi.Graph (comap_field coord_le relative_map)

variable [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)}
  (K : Keys ρ) (D : FaceAction S (Face d) X)

open Szemeredi.Graph (limit limit_fixed limit_map)
open Szemeredi.Moments.Grid (Pair replicate measureGraph whole)

variable (F : Family d S) (q : Ultrafilter S)
variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable [StandardBorelSpace X] [Nonempty X]

open Szemeredi.Seeds.Grid (gridLaw gridWit gridWit_mp Base)
open Szemeredi.Moments.Grid (view view_meas grownLabels marked_labels)
attribute [local instance] Ultrafilter.mul


/-! ## Step one on arbitrary enlarged lists

The auxiliary draws are independent of the entire marked list. The
equality includes that list and the labels at every cell of the grid. -/

abbrev reference := law K D F (lawSeeds d) q

abbrev witness (ν : ProbabilityMeasure (Cell (Face d) X)) :=
  law K D F (witnessKeys K ν) q

theorem full_hierarchy (hc : Captures K D F) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) :
    Hierarchy (reference K D F q) (witness K D F q ν) := by
  obtain ⟨hp,ht⟩ := good_both K D h hr hw
  exact hierarchy_of_good K D F _ q hc hp ht (agree_witness K h)

theorem base (hc : Captures K D F) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) :
    Base (reference K D F q : Measure (Full d (Record X))) :=
  (full_hierarchy K D F q hc h hr hw).relative

theorem center_hierarchy (hc : Captures K D F) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) :
    Hierarchy (originLaw (reference K D F q)) (originLaw (witness K D F q ν)) :=
  origin_hierarchy (full_hierarchy K D F q hc h hr hw)

omit [StandardBorelSpace X] [Nonempty X] in
theorem initial_graph :
    MeasurePreserving (fun z => (old z,newGrid z))
      (reference K D F q : Measure (Full d (Record X)))
      (measureGraph (replicate D) q (gridRef K)) :=
  physical_mp K D F (lawSeeds d) q (gridRef_mp K)

omit [StandardBorelSpace X] [Nonempty X] in
theorem witness_graph :
    MeasurePreserving (fun z => (old z,newGrid z))
      (witness K D F q ν : Measure (Full d (Record X)))
      (measureGraph (replicate D) q (gridWit K ν)) :=
  physical_mp K D F (witnessKeys K ν) q (gridWit_mp K)

def unpack (z : Cell (Face d) (Record X)) : Pair (Face d) X :=
  (fun j => (z j).1,fun j => (z j).2.1)

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem unpack_meas : Measurable (unpack (X := X) (d := d)) :=
  (Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply j)).prodMk
    (Measurable.of_eval fun j => measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))

omit [StandardBorelSpace X] [Nonempty X] in
theorem center_graph {α : ProbabilityMeasure (Full d X)} {π : ProbabilityMeasure (Full d (Record X))}
    (hp : MeasurePreserving (fun z => (old z,newGrid z))
      (π : Measure (Full d (Record X))) (measureGraph (replicate D) q α))
    (h : MeasurePreserving (view 0) (α : Measure (Full d X)) (ν : Measure (Cell (Face d) X))) :
    MeasurePreserving unpack (originLaw π : Measure (Cell (Face d) (Record X)))
      (limit q (D.motion.graph ν) : Measure (Pair (Face d) X)) :=
  pushed (view_meas 0) unpack_meas
    ((Grid.project_whole (p := cell 0) q h (Grid.replicate_act D 0)).comp hp)

omit [Nonempty X] in
theorem center_graphs (h : Hierarchy ρ ν) :
    MeasurePreserving unpack
      (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X)))
      (limit q (D.motion.graph ρ) : Measure (Pair (Face d) X)) ∧
    MeasurePreserving unpack
      (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X)))
      (limit q (D.motion.graph ν) : Measure (Pair (Face d) X)) := by
  have H := gridLaw K h
  exact ⟨center_graph D q (initial_graph K D F q) (H.reference 0),
    center_graph D q (witness_graph K D F q) H.witness⟩

open Szemeredi.Graph.Lift (marked)

theorem labels_eq {Z : Type} [MeasurableSpace Z] {L : Cell (Face d) X → Z}
    (h : Hierarchy ρ ν) (hr : D.consistent ρ) (ht : D.motion.Sends ρ ρ q) (hi : q * q = q)
    (hl : Measurable[((D.proper hr).join ht).factor] L) :
    marked (reference K D F q : Measure (Full d (Record X))) (noise (Node d))
      (grownLabels K L old) =
    marked (reference K D F q : Measure (Full d (Record X))) (noise (Node d))
      (grownLabels K L newGrid) :=
  marked_labels K hr ht h hi hl (initial_graph K D F q)

end Szemeredi.Moments.Listing
