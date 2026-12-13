module
public import Szemeredi.MomentsMarkedLaws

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


/-! ## Actual marks at one distinguished cell -/

abbrev Source (d : ℕ) (X : Type) := World (Face d) X

abbrev source (ν : ProbabilityMeasure (Cell (Face d) X)) : ProbabilityMeasure (Source d X) :=
  ⟨extended ν,inferInstance⟩

def move (s : S) (z : Source d X) (j : Face d) : Record X :=
  (z.1 j,D.act s j (z.1 j),F.code s j (K.bundle z))

theorem move_meas (s : S) : Measurable (move K D F s) :=
  Measurable.of_eval fun i =>
    let h := (measurable_pi_apply i).comp (measurable_fst (β := Aux (Face d)))
    h.prodMk (((D.mp s i).measurable.comp h).prodMk ((F.code_meas s i).comp K.bundle_meas))

theorem move_local (s : S) (j : Face d) :
    Measurable[(field X (Iic j)).prod (field unitInterval (Iic j))]
      (fun z => move K D F s z j) := by
  let _ : MeasurableSpace (Cell (Face d) X) := field X (Iic j)
  let _ : MeasurableSpace (Aux (Face d)) := field unitInterval (Iic j)
  have hx (i : Face d) (hi : i ≤ j) :
      Measurable (fun z : Source d X => z.1 i) :=
    (show Measurable (fun z : Cell (Face d) X => z i) from measurable_iff_comap_le.mpr
      (le_localField (coordinate X) (show i ∈ Iic j from hi))).comp measurable_fst
  have hu (i : Face d) (hi : i ≤ j) :
      Measurable (fun z : Source d X => z.2 i) :=
    (show Measurable (fun z : Aux (Face d) => z i) from measurable_iff_comap_le.mpr
      (le_localField (coordinate unitInterval) (show i ∈ Iic j from hi))).comp measurable_snd
  have hv : Measurable (fun z : Source d X => retain j (K.bundle z)) := by
    apply Measurable.of_eval
    intro i
    by_cases h : support i ≤ j
    · simp only [retain,ite_eq_left h]
      exact (K.mi _).comp ((hx _ h).prodMk (hu _ h))
    simp only [retain,ite_eq_right h]
    exact measurable_const
  exact (hx j le_rfl).prodMk (((D.mp s j).measurable.comp (hx j le_rfl)).prodMk
    (Measurable.of_eval fun n =>
      (Szemeredi.Seeds.measurable_readBit s (F.enumerate n).val).comp hv))

theorem move_insert (s : S) (z : Source d X) (v : Noise d)
    (he : K.replay (K.bundle z) = z.1) :
    view 0 (run K D F s (insertOrigin K (z,v))) = move K D F s z := by
  have h : insertOrigin K (z,v) ∘ cell 0 = K.bundle z := put_origin _
  have hr : roll K (insertOrigin K (z,v)) ∘ cell 0 = z.1 :=
    (roll_cell K _ 0).trans ((congrArg K.replay h).trans he)
  funext j
  have hi : roll K (insertOrigin K (z,v)) (cell 0 j) = z.1 j := congrFun hr j
  rw [view,Function.comp_apply,run_cell,hi,h]
  rfl

variable [MeasurableEq X]

theorem actual_mp (h : Hierarchy ρ ν) {σ : ProbabilityMeasure (Noise d)}
    (hi : MeasurePreserving (insertOrigin K) (inputLaw ν) (σ : Measure (Noise d))) (s : S) :
    MeasurePreserving (move K D F s) (extended ν)
      (originLaw (σ.map (run K D F s)) : Measure (Cell (Face d) (Record X))) := by
  have hp : MeasurePreserving (run K D F s) (σ : Measure (Noise d))
      (σ.map (run K D F s) : Measure (Full d (Record X))) :=
    ⟨run_meas K D F s,rfl⟩
  have he : move K D F s ∘ Prod.fst =ᵐ[inputLaw ν]
      view 0 ∘ run K D F s ∘ insertOrigin K := by
    have hh : MeasurePreserving Prod.fst (inputLaw ν) (extended ν) := measurePreserving_fst
    filter_upwards [hh.quasiMeasurePreserving.ae_eq_comp
      (K.replay_bundle (K.recovers_witness h))] with z hz
    exact (move_insert K D F s z.1 z.2 hz).symm
  refine ⟨move_meas K D F s,?_⟩
  have hfst : MeasurePreserving Prod.fst (inputLaw ν) (extended ν) := measurePreserving_fst
  calc
    _ = (inputLaw ν).map (move K D F s ∘ Prod.fst) :=
      (congrArg (Measure.map (move K D F s)) hfst.map_eq.symm).trans
        (Measure.map_map (move_meas K D F s) measurable_fst)
    _ = _ := (Measure.map_congr he).trans ((originLaw_mp _).comp (hp.comp hi)).map_eq

end Szemeredi.Moments.Listing
