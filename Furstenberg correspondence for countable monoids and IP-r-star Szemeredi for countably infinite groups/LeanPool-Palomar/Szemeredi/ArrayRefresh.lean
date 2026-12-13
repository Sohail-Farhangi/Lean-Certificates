module
public import Szemeredi.ArrayGrowEquivariant

/-! # Auxiliary kernel over a single distinguished cell -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)
open Graph.Lift

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

theorem zeroSupport_mono : Monotone (zeroSupport (d := d)) := by
  intro u v h i hi
  exact (mem_zeroSupport _ _).mpr (h i 0 ((mem_zeroSupport _ _).mp hi))

@[simp] theorem zeroSupport_cell (j : Face d) : zeroSupport (cell 0 j) = j := by
  refine Subtype.ext (Finset.ext fun i => ?_)
  by_cases h : i ∈ j.val <;> simp [h]

theorem refresh_origin (z : Pack d X) : refresh K z ∘ cell 0 = z.1 := by
  funext j
  rw [Function.comp_apply, refresh_apply, ite_eq_left (origin_zero j),zeroSupport_cell]

theorem refresh_local : LocalGrid zeroSupport (refresh K) := by
  intro u
  induction u using (node_wf d).induction with
  | h u ih =>
    let _ := field X (Iic (zeroSupport u))
    by_cases h : origin u
    · simp only [refresh_apply _ _ u,ite_eq_left h]
      exact (measurable_iff_comap_le.mpr (le_localField (coordinate X)
        (mem_Iic.mpr le_rfl))).comp measurable_fst
    simp only [refresh_apply _ _ u,ite_eq_right h]
    refine (K.md _).comp ((Measurable.of_eval fun i => ?_).prodMk
      ((measurable_pi_apply _).comp measurable_snd))
    refine (ih _ (child_lt u i)).mono (sup_le_sup_right (MeasurableSpace.comap_mono ?_) _) le_rfl
    exact iSup_le fun j => iSup_le fun hj => le_localField _ (show j ∈ Iic (zeroSupport u) from
      le_trans hj (zeroSupport_mono (child_lt u i).le))

theorem refresh_roll (z : Input d X) (he : K.replay (K.bundle z.1) = z.1.1) :
    refresh K (z.1.1,z.2) = roll K (insertOrigin K z) := by
  have hr : roll K (insertOrigin K z) ∘ cell 0 = z.1.1 := by
    rw [roll_cell]
    exact (congrArg K.replay (put_origin _)).trans he
  funext u
  induction u using (node_wf d).induction with
  | h u ih =>
    by_cases h : origin u
    · exact (congrArg _ (origin_eq u h).symm).trans
        ((congrFun ((refresh_origin K (z.1.1,z.2)).trans hr.symm) (support u)).trans
          (congrArg _ (origin_eq u h)))
    rw [refresh_apply,ite_eq_right h,roll_draw _ _ u]
    exact congrArg (K.draw _) (Prod.ext (funext fun i => ih _ (child_lt u i))
      (by simp [insertOrigin,put,h]))

theorem refresh_mp [MeasurableEq X] (h : Hierarchy ρ ω) :
    MeasurePreserving (refresh K) ((ω : Measure (Cell (Face d) X)).prod (noise _))
      (gridWit K ω : Measure (Full d X)) := by
  have hm : MeasurePreserving (Prod.map Prod.fst id) (inputLaw ω)
      ((ω : Measure (Cell (Face d) X)).prod (noise _)) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  apply push_mp hm (refresh_local K).meas
  have he : refresh K ∘ Prod.map Prod.fst id =ᵐ[inputLaw ω] roll K ∘ insertOrigin K := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      (K.replay_bundle (K.recovers_witness h))] with z hz
    exact refresh_roll K z hz
  refine ⟨(refresh_local K).meas.comp hm.measurable,?_⟩
  rw [Measure.map_congr he]
  exact ((gridWit_mp K).comp (replaced_mp K)).map_eq

end Szemeredi.Seeds.Grid
