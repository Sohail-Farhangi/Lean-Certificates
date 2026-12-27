module
public import Szemeredi.MomentsMove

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


open Szemeredi.Seeds.Grid (gridLaw gridWit gridWit_mp Base)
open Szemeredi.Moments.Grid (view view_meas grownLabels marked_labels)
attribute [local instance] Ultrafilter.mul

open Szemeredi.Graph.Hierarchy (World uniform extended)
open Szemeredi.Seeds.Grid (insertOrigin inputLaw insert_mp replaced_mp put_origin roll_cell)
variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
open Szemeredi.Graph (limit_tendsto)


/-! ## Actual one-cell limits for both sides -/

theorem actual_limit (h : Hierarchy ρ ν)
    {σ : ProbabilityMeasure (Noise d)}
    (hi : MeasurePreserving (insertOrigin K) (inputLaw ν) (σ : Measure (Noise d))) :
    Tendsto (fun s => (source ν).map (move K D F s)) (q : Filter S)
      (𝓝 (originLaw (law K D F σ q))) := by
  have he : (fun s => (source ν).map (move K D F s)) =
      fun s => (σ.map (run K D F s)).map (view 0) :=
    funext fun s => ProbabilityMeasure.toMeasure_injective (actual_mp K D F h hi s).map_eq
  rw [he]
  exact (ProbabilityMeasure.continuous_map (continuous_pi fun i =>
    continuous_apply (cell 0 i))).continuousAt.tendsto.comp
      (limit_tendsto q (fun s => σ.map (run K D F s)))

theorem reference_limit (h : Hierarchy ρ ν) :
    Tendsto (fun s => (source ρ).map (move K D F s)) (q : Filter S)
      (𝓝 (originLaw (reference K D F q))) :=
  actual_limit K D F q (Grid.hierarchy_reference h) (σ := lawSeeds d) (insert_mp K h)

theorem witness_limit (h : Hierarchy ρ ν) :
    Tendsto (fun s => (source ν).map (move K D F s)) (q : Filter S)
      (𝓝 (originLaw (witness K D F q ν))) :=
  actual_limit K D F q h (σ := witnessKeys K ν) (replaced_mp K)

theorem source_graph [StandardBorelSpace X] (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν) (ht : D.motion.Sends ρ ρ q)
    (hs : D.motion.Sends ν ρ q) :
    MeasurePreserving (Prod.fst ∘ unpack)
      (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X))) (ρ : Measure _) ∧
    MeasurePreserving (Prod.snd ∘ unpack)
      (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X))) (ρ : Measure _) ∧
    MeasurePreserving (Prod.fst ∘ unpack)
      (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X))) (ν : Measure _) ∧
    MeasurePreserving (Prod.snd ∘ unpack)
      (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X))) (ρ : Measure _) := by
  obtain ⟨ha,hb⟩ := center_graphs K D F q h
  exact ⟨(((D.proper hr).join ht).input.comp ha), (((D.proper hr).join ht).output.comp ha),
    (((D.proper hw).join hs).input.comp hb), (((D.proper hw).join hs).output.comp hb)⟩

end Szemeredi.Moments.Listing
