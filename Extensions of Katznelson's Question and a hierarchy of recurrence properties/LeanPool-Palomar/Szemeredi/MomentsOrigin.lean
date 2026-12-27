module
public import Szemeredi.MomentsInserted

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

variable [mx : MeasurableSpace X]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)}
  {α β : ProbabilityMeasure (Full d X)}
open Szemeredi.Seeds.Grid (cell_mono support_mono support_strict cell_lt)
open Szemeredi.Moments.Grid (view view_meas)

open Szemeredi.Seeds.Grid (replaced replaced_mp insertOrigin insert_meas insert_mp inputLaw
  gridWit gridWit_mp gridLaw put)
open Szemeredi.Graph.Hierarchy (World extended)


/-! ## The hierarchy on a single marked cell -/

theorem field_at (X : Type) [MeasurableSpace X] (s : Fin d → ℕ) (I : Set (Face d)) :
    (field X I).comap (view s) = field X (cell s '' I) := by
  rw [comap_field]
  apply le_antisymm
  · exact iSup_le fun i => iSup_le fun hi =>
      le_localField (coordinate X) (mem_image_of_mem (cell s) hi)
  refine iSup_le fun u => iSup_le fun hu => ?_
  obtain ⟨j,hj,rfl⟩ := hu
  exact le_localField (fun i : Face d => coordinate X (cell s i)) hj

theorem below_at (s : Fin d → ℕ) (i : Face d) :
    cell s '' Iio i = Iio (cell s i) := by
  apply subset_antisymm
  · rintro _ ⟨j,hj,rfl⟩
    exact cell_lt hj
  intro u hu
  have hi := support_strict (show u < cell s i from hu)
  rw [support_cell] at hi
  exact ⟨support u,hi,cell_of_le (le_of_lt hu)⟩

theorem hierarchy_at [MeasurableEq X] (h : Hierarchy α β) (s : Fin d → ℕ)
    (hp : MeasurePreserving (view s) (α : Measure (Full d X)) (ρ : Measure (Cell (Face d) X)))
    (ht : MeasurePreserving (view s) (β : Measure (Full d X)) (ν : Measure (Cell (Face d) X))) : Hierarchy ρ ν := by
  refine ⟨?_,?_,?_⟩
  · intro j
    apply relative_map hp (coord_le _) (field_le _) (field_le _)
    rw [field_at,field_at,below_at,show (coordinate X j).comap (view s) =
      coordinate X (cell s j) from by rw [coordinate,MeasurableSpace.comap_comp]; rfl]
    refine Szemeredi.Seeds.RelativeTo.shrink (h.relative (cell s j)) (coord_le _) (field_le _)
      (Grid.field_mono ?_) (Grid.field_mono ?_)
    · rintro _ ⟨i,hi,rfl⟩ hji
      exact hi (by simpa only [support_cell] using support_mono hji)
    intro u hu
    rw [← below_at] at hu
    obtain ⟨i,hi,rfl⟩ := hu
    exact ⟨i,not_le_of_gt hi,rfl⟩
  · intro j i hij
    obtain ⟨f,hf,he,he'⟩ := h.restrict (cell s j) (cell s i) (cell_mono s hij)
    have hm : MeasurableSet {z : Cell (Face d) X | z i = f (z j)} :=
      measurableSet_eq_fun (measurable_pi_apply _) (hf.comp (measurable_pi_apply _))
    refine ⟨f,hf,?_,?_⟩
    · rw [← hp.map_eq]
      exact (ae_map_iff hp.measurable.aemeasurable hm).mpr he
    rw [← ht.map_eq]
    exact (ae_map_iff ht.measurable.aemeasurable hm).mpr he'
  · intro j
    rw [← hp.map_eq,← ht.map_eq,Measure.map_map (measurable_pi_apply _) hp.measurable,
      Measure.map_map (measurable_pi_apply _) ht.measurable]
    exact h.agree (cell s j)

def originLaw (α : ProbabilityMeasure (Full d X)) : ProbabilityMeasure (Cell (Face d) X) :=
  α.map (view 0)

theorem originLaw_mp (α : ProbabilityMeasure (Full d X)) :
    MeasurePreserving (view 0) (α : Measure (Full d X)) (originLaw α : Measure (Cell (Face d) X)) :=
  ⟨view_meas _,rfl⟩

theorem origin_hierarchy [MeasurableEq X] (h : Hierarchy α β) :
    Hierarchy (originLaw α) (originLaw β) :=
  hierarchy_at h 0 (originLaw_mp α) (originLaw_mp β)

end Szemeredi.Moments.Listing
