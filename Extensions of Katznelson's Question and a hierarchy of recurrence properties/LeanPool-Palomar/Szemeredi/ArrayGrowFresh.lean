module
public import Szemeredi.ArrayGrowLaw

/-! # Auxiliary nodes remain fresh over the full marked array -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform)

section

variable {X Y : Type*} {p q : MeasurableSpace Y}
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

theorem independent_extra (ρ : Measure X) [IsProbabilityMeasure ρ]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    (hp : p ≤ mY) (hq : q ≤ mY) (hi : Indep p q ν) :
    Indep (mX.comap (Prod.fst : X × Y → X) ⊔ p.comap Prod.snd)
      (q.comap Prod.snd) (ρ.prod ν) := by
  apply (Indep_iff _ _ _).mpr
  intro A B hA hB
  obtain ⟨D,hD,rfl⟩ := measurableSet_comap.mp hB
  have hm : MeasurableSet A :=
    sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono hp).trans measurable_snd.comap_le)
      _ hA
  have hs : ∀ x : X, MeasurableSet[p] (Prod.mk x ⁻¹' A) := by
    intro x
    have h : Measurable[p,mX.prod p] (Prod.mk x) := measurable_const.prodMk measurable_id
    exact h hA
  rw [Measure.prod_apply (hm.inter (measurable_snd (hq _ hD))), Measure.prod_apply hm,
    (measurePreserving_snd (μ := ρ) (ν := ν)).measure_preimage (hq _ hD).nullMeasurableSet,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hm)]
  exact lintegral_congr_ae (Eventually.of_forall fun x =>
    (Indep_iff _ _ _).mp hi _ _ (hs x) hD)

end

variable {d : ℕ} {X L : Type} [MeasurableSpace X] [m : MeasurableSpace L]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {a : L → Full d X}

def augment (a : L → Full d X) : L × Noise d → Full d X := grow K ∘ Prod.map a id

theorem augment_meas (ha : Measurable a) : Measurable (augment K a) :=
  (grow_meas K).comp (ha.prodMap measurable_id)

theorem augment_local (ha : Measurable a) (u : Node d) :
    Measurable[m.prod (field unitInterval (Iic u)),_] (fun z => augment K a z u) := by
  induction u using (node_wf d).induction with
  | h u ih =>
    let _ := field unitInterval (Iic u)
    by_cases h : onlyA u
    · simp only [augment,Function.comp_apply,grow_apply K _ u,ite_eq_left h]
      exact ((measurable_pi_apply _).comp ha).comp measurable_fst
    simp only [augment,Function.comp_apply,grow_apply K _ u,ite_eq_right h]
    refine (K.md _).comp ((Measurable.of_eval fun i => ?_).prodMk
      ((measurable_iff_comap_le.mpr (le_localField (coordinate unitInterval) (mem_Iic.mpr le_rfl))).comp measurable_snd))
    refine (ih _ (child_lt u i)).mono (sup_le_sup_left (MeasurableSpace.comap_mono ?_) _) le_rfl
    exact iSup_le fun j => iSup_le fun hj => le_localField _ (show j ∈ Iic u from
      le_trans hj (child_lt u i).le)

abbrev augmented (a : L → Full d X) (u : Node d) :=
  m.comap (Prod.fst : L × Noise d → L) ⊔ (field X {i | ¬ u ≤ i}).comap (augment K a)

theorem augment_external (ha : Measurable a) (u : Node d) :
    augmented K a u ≤ m.comap (Prod.fst : L × Noise d → L) ⊔ (otherInfo u).comap Prod.snd := by
  refine sup_le le_sup_left ?_
  conv_lhs => simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  refine (augment_local K ha i).comap_le.trans (sup_le_sup_left (MeasurableSpace.comap_mono ?_) _)
  exact iSup_le fun k => iSup_le fun hk => le_localField (coordinate unitInterval)
    (show k ∈ {r | r ≠ u} from fun he => hi (he ▸ hk))

omit m in
theorem augment_attached (u : Node d) (h : ¬ onlyA u) :
    (coordinate X u).comap (augment K a) ≤ (keyInfo u).comap Prod.snd ⊔
      (field X (Iio u)).comap (augment K a) := by
  rw [coordinate,MeasurableSpace.comap_comp]
  let _ := (keyInfo u).comap Prod.snd ⊔ (field X (Iio u)).comap (augment K a)
  apply measurable_iff_comap_le.mp
  have hu : Measurable (fun z : L × Noise d => z.2 u) := by
    apply measurable_iff_comap_le.mpr
    exact le_trans (show _ ≤ (keyInfo u).comap Prod.snd by rw [keyInfo,coordinate,comap_comp]; exact le_rfl)
      le_sup_left
  have hp : Measurable (fun z => fun i : Iio (support u) => augment K a z (child u i)) := by
    apply Measurable.of_eval
    intro i
    apply measurable_iff_comap_le.mpr
    have hh := (show (coordinate X (child u i)).comap (augment K a) ≤
        (keyInfo u).comap Prod.snd ⊔ (field X (Iio u)).comap (augment K a) from
      (MeasurableSpace.comap_mono (le_localField (coordinate X)
        (mem_Iio.mpr (child_lt u i)))).trans le_sup_right)
    rw [coordinate,MeasurableSpace.comap_comp] at hh
    exact hh
  simp only [Function.comp_def,augment,grow_apply K _ u,ite_eq_right h]
  exact (K.md _).comp (hp.prodMk hu)

theorem augment_relative (ξ : Measure L) [IsProbabilityMeasure ξ] (ha : Measurable a)
    (u : Node d) (h : ¬ onlyA u) :
    RelativeTo (ξ.prod (noise _)) ((coordinate X u).comap (augment K a)) (augmented K a u)
      ((field X (Iio u)).comap (augment K a)) := by
  have hout := Graph.Hierarchy.field_le X {i | ¬ u ≤ i}
  have hpar : field X (Iio u) ≤ field X {i | ¬ u ≤ i} :=
    iSup_le fun i => iSup_le fun he => le_localField (coordinate X)
      (show i ∈ {r | ¬ u ≤ r} from (show i < u from he).not_ge)
  have hi := independent_extra ξ (Graph.Hierarchy.field_le _ _) (measurable_pi_apply u).comap_le
    (noise_indep u).symm
  refine relative_of_innovation
    (sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono hout).trans (augment_meas K ha).comap_le))
    ((MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le).trans measurable_snd.comap_le)
    ((MeasurableSpace.comap_mono hpar).trans le_sup_right)
    (indep_of_indep_of_le_right hi.symm (augment_external K ha u)) (augment_attached K u h)

end Szemeredi.Seeds.Grid
