module
public import Szemeredi.ArrayInsert

/-! # Freshness of all off-origin coordinates after substitution -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def replaced (ω : ProbabilityMeasure (Cell (Face d) X)) : Measure (Noise d) :=
  (inputLaw ω).map (insertOrigin K)

instance replaced_prob : IsProbabilityMeasure (replaced K ω) :=
  (Measure.isProbabilityMeasure_map_iff (insert_meas K).aemeasurable).mpr inferInstance

theorem replaced_mp : MeasurePreserving (insertOrigin K) (inputLaw ω) (replaced K ω) :=
  ⟨insert_meas K,rfl⟩

theorem other_fixed (j : Node d) (z : World (Face d) X) :
    Measurable[otherInfo j,otherInfo j] (fun v => insertOrigin K (z,v)) := by
  apply measurable_iff_comap_le.mpr
  simp only [otherInfo,field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  by_cases h : origin i
  · simp only [Function.comp_def,insertOrigin,put,ite_eq_left h,comap_const]
    exact bot_le
  simp only [Function.comp_def,insertOrigin,put,ite_eq_right h]
  exact le_localField (coordinate unitInterval) hi

theorem inserted_key {j : Node d} (hj : ¬ origin j) {A : Set (Noise d)}
    (ha : MeasurableSet[keyInfo j] A) (z : World (Face d) X) :
    (fun v => insertOrigin K (z,v)) ⁻¹' A = A := by
  obtain ⟨D,_,rfl⟩ := measurableSet_comap.mp ha
  ext u
  simp [insertOrigin,put,hj]

theorem inserted_indep {j : Node d} (hj : ¬ origin j) :
    Indep (keyInfo j) (otherInfo j) (replaced K ω) := by
  apply (Indep_iff _ _ _).mpr
  intro A B hA hB
  have ha : MeasurableSet A := (measurable_pi_apply j).comap_le _ hA
  have hb : MeasurableSet B := Graph.Hierarchy.field_le _ _ _ hB
  have hm := insert_meas K
  have he : insertOrigin K ⁻¹' A = Prod.snd ⁻¹' A := by
    ext z
    exact Set.ext_iff.mp (inserted_key K hj hA z.1) z.2
  rw [replaced,Measure.map_apply hm (ha.inter hb),Measure.map_apply hm ha,Measure.map_apply hm hb,
    preimage_inter,he,(measurePreserving_snd (μ := extended ω) (ν := noise _)).measure_preimage
      ha.nullMeasurableSet,Measure.prod_apply ((measurable_snd ha).inter (hm hb)),
    Measure.prod_apply (hm hb),← lintegral_const_mul _ (measurable_measure_prodMk_left (hm hb))]
  exact lintegral_congr_ae (Eventually.of_forall fun z =>
    (Indep_iff _ _ _).mp (noise_indep j) _ _ hA (other_fixed K j z hB))

end Szemeredi.Seeds.Grid
