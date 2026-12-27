module
public import Szemeredi.ArrayFreshNode

/-! # Substitution of the witness keys at the origin -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def put (z : Aux (Face d) × Noise d) (j : Node d) : unitInterval :=
  if origin j then z.1 (support j) else z.2 j

theorem put_meas : Measurable (put (d := d)) := by
  apply Measurable.of_eval
  intro j
  by_cases h : origin j
  · simp only [put,ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [put,ite_eq_right h]
  exact (measurable_pi_apply _).comp measurable_snd

theorem put_origin (z : Aux (Face d) × Noise d) : put z ∘ cell 0 = z.1 := by
  funext i
  simp [put,origin_zero]

theorem put_mp :
    MeasurePreserving (put (d := d)) ((uniform (Face d)).prod (noise (Node d))) (noise (Node d)) := by
  let f := fun u : Noise d => u ∘ cell 0
  have hf : MeasurePreserving f (noise (Node d)) (uniform (Face d)) := noise_finite (cell_inj _)
  have hp := hf.prod (MeasurePreserving.id (noise (Node d)))
  have he : put ∘ Prod.map f id = Independent.cut {j | origin j} := by
    funext z j
    by_cases h : origin j
    · simp [put,Independent.cut,f,h,origin_eq _ h]
    simp [put,Independent.cut,h]
  refine ⟨put_meas,?_⟩
  rw [← hp.map_eq,Measure.map_map put_meas hp.measurable,he]
  exact (Independent.cut_mp (independent_fields _) _).map_eq

abbrev Input (d : ℕ) (X : Type) := World (Face d) X × Noise d

abbrev inputLaw (ω : ProbabilityMeasure (Cell (Face d) X)) : Measure (Input d X) :=
  (extended ω).prod (noise _)

def insertOrigin (z : Input d X) := put (K.bundle z.1,z.2)

theorem insert_meas : Measurable (insertOrigin K) :=
  put_meas.comp (K.bundle_meas.prodMap measurable_id)

theorem insert_mp (h : Hierarchy ρ ω) :
    MeasurePreserving (insertOrigin K) (inputLaw ρ) (noise _) :=
  put_mp.comp ((K.bundle_mp h).prod (MeasurePreserving.id _))

theorem inserted_section {s : Fin d → ℕ} {i : Fin d} (hs : s i ≠ 0) (v : Noise d) :
    Measurable[localField K.info (Iic (Graph.opposite i))]
      (fun z => insertOrigin K (z,v) ∘ cell s) := by
  let _ := localField K.info (Iic (Graph.opposite i))
  apply Measurable.of_eval
  intro j
  by_cases h : origin (cell s j)
  · have ht : j ≤ Graph.opposite i := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨fun he => hs ((origin_iff _ _).mp h i (he ▸ hk)),
        Finset.mem_univ _⟩
    simp only [Function.comp_apply,insertOrigin,put,ite_eq_left h,support_cell]
    exact measurable_iff_comap_le.mpr (le_localField K.info (show j ∈ Iic (Graph.opposite i) from ht))
  simp only [Function.comp_apply,insertOrigin,put,ite_eq_right h]
  exact measurable_const

theorem inserted_off (h : Hierarchy ρ ω) {s : Fin d → ℕ} (hs : s ≠ 0) :
    MeasurePreserving (fun z => insertOrigin K z ∘ cell s) (inputLaw ω) (uniform (Face d)) := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hs)
  have hm : MeasurePreserving (fun z => insertOrigin K z ∘ cell s) (inputLaw ρ) (uniform (Face d)) :=
    (noise_finite (cell_inj s)).comp (insert_mp K h)
  refine ⟨hm.measurable,?_⟩
  refine (Measure.ext fun D hd => ?_).trans hm.map_eq
  rw [Measure.map_apply hm.measurable hd,Measure.map_apply hm.measurable hd,
    Measure.prod_apply_symm (hm.measurable hd),Measure.prod_apply_symm (hm.measurable hd)]
  exact lintegral_congr_ae (Eventually.of_forall fun v =>
    K.agree_local _ (h.agree_lower (Graph.opposite i)) _ (inserted_section K (s := s) hi v hd))

end Szemeredi.Seeds.Grid
