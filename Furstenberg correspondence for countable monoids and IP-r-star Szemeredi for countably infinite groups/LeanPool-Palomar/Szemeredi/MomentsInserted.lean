module
public import Szemeredi.MomentsDecode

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

open Szemeredi.Seeds.Grid (replaced replaced_mp insertOrigin insert_meas insert_mp inputLaw
  gridWit gridWit_mp gridLaw put)
open Szemeredi.Graph.Hierarchy (World extended)


/-! ## Transfer to the distinguished witness with all extra bits in place -/

abbrev witnessKeys (K : Keys ρ) (ν : ProbabilityMeasure (Cell (Face d) X)) :
    ProbabilityMeasure (Noise d) := ⟨replaced K ν,inferInstance⟩

theorem on_lower (j : Node d) (v : Noise d) :
    Measurable[localField K.info (Iic (support j)), (shape d).field j]
      (fun z => insertOrigin K (z,v)) := by
  apply measurable_iff_comap_le.mpr
  change (field unitInterval (Iic j)).comap _ ≤ _
  simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  by_cases h : origin i
  · simp only [insertOrigin,put,Function.comp_def,ite_eq_left h]
    exact le_localField K.info
      (show support i ∈ Iic (support j) from Szemeredi.Seeds.Grid.support_mono hi)
  simp only [insertOrigin,put,Function.comp_def,ite_eq_right h,MeasurableSpace.comap_const]
  exact bot_le

theorem agree_witness (h : Hierarchy ρ ν) (j : Node d) (A : Set (Noise d))
    (ha : MeasurableSet[(shape d).field j] A) :
    (witnessKeys K ν : Measure (Noise d)) A = noise (Node d) A := by
  have ha' := (shape d).le j _ ha
  have hm := insert_meas K ha'
  rw [← (insert_mp K h).map_eq]
  change (inputLaw ν).map (insertOrigin K) A = _
  rw [Measure.map_apply (insert_meas K) ha',Measure.map_apply (insert_meas K) ha',
    inputLaw,inputLaw,Measure.prod_apply_symm hm,Measure.prod_apply_symm hm]
  exact lintegral_congr (fun v => K.agree_local _ (h.agree_lower (support j)) _ (on_lower K j v ha))

variable [MeasurableEq X]

theorem good_both (h : Hierarchy ρ ν) (hr : D.consistent ρ) (hw : D.consistent ν) :
    Good K D (lawSeeds d) ∧ Good K D (witnessKeys K ν) := by
  have ht := (gridLaw K h).replicate_consistent hr hw
  exact ⟨fun u => (ht.1 u).comp (gridRef_mp K),fun u => (ht.2 u).comp (gridWit_mp K)⟩

end Szemeredi.Moments.Listing
