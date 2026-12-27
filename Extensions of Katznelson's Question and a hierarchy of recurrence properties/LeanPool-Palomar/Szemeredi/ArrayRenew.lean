module
public import Szemeredi.ArrayRefresh

/-! # Reconstruction of hidden auxiliary keys from the visible old grid -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X L : Type} [MeasurableSpace X] [m : MeasurableSpace L]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {a : L → Cell (Face d) X} {ξ : Measure L}

def fresh (a : L → Cell (Face d) X) : L × Noise d → Full d X :=
  refresh K ∘ Prod.map a id

theorem fresh_meas (ha : Measurable a) : Measurable (fresh K a) :=
  (refresh_local K).meas.comp (ha.prodMap measurable_id)

theorem fresh_mp [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving a ξ (ω : Measure (Cell (Face d) X))) [IsProbabilityMeasure ξ] :
    MeasurePreserving (fresh K a) (ξ.prod (noise _)) (gridWit K ω : Measure (Full d X)) :=
  (refresh_mp K h).comp (ha.prod (MeasurePreserving.id _))

theorem fresh_node (ha : Measurable a) (u : Node d) :
    Measurable[m.prod (field unitInterval (Iic u)),_] (fun z => fresh K a z u) := by
  induction u using (node_wf d).induction with
  | h u ih =>
    let _ := field unitInterval (Iic u)
    by_cases h : origin u
    · simp only [fresh,Function.comp_apply,refresh_apply K _ u,ite_eq_left h]
      exact ((measurable_pi_apply _).comp ha).comp measurable_fst
    simp only [fresh,Function.comp_apply,refresh_apply K _ u,ite_eq_right h]
    refine (K.md _).comp ((Measurable.of_eval fun i => ?_).prodMk
      ((measurable_iff_comap_le.mpr (le_localField (coordinate unitInterval) (mem_Iic.mpr le_rfl))).comp measurable_snd))
    refine (ih _ (child_lt u i)).mono (sup_le_sup_left (MeasurableSpace.comap_mono ?_) _) le_rfl
    exact iSup_le fun j => iSup_le fun hj => le_localField _ (show j ∈ Iic u from
      le_trans hj (child_lt u i).le)

def back (u : Node d) (x : Full d X) : Iio (support u) → X := fun i => x (child u i)

theorem back_meas (u : Node d) : Measurable (back (X := X) u) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem fresh_away (ha : Measurable a) {u v : Node d} (hu : ¬ u ≤ v) :
    Measurable[m.prod (otherInfo u),_] (fun z => fresh K a z v) :=
  (fresh_node K ha v).mono (sup_le_sup_left (MeasurableSpace.comap_mono
    (iSup_le fun i => iSup_le fun hi => le_localField (coordinate unitInterval)
      (show i ∈ {j | j ≠ u} from fun he => hu (he ▸ hi)))) _) le_rfl

theorem away_le (u : Node d) : m.prod (otherInfo u) ≤
    (inferInstance : MeasurableSpace (L × Noise d)) :=
  sup_le measurable_fst.comap_le
    ((MeasurableSpace.comap_mono (Graph.Hierarchy.field_le _ _)).trans measurable_snd.comap_le)

theorem fresh_relative (ξ : Measure L) [IsProbabilityMeasure ξ]
    (ha : Measurable a) (u : Node d) (h : ¬ origin u) :
    RelativeTo (ξ.prod (noise _)) (observed fun z => fresh K a z u) (m.prod (otherInfo u))
      (observed (back u ∘ fresh K a)) := by
  have hp : Measurable[m.prod (otherInfo u),_] (back u ∘ fresh K a) := by
    let _ := otherInfo u
    exact Measurable.of_eval fun i => fresh_away K ha (child_lt u i).not_ge
  have hi := independent_extra ξ (Graph.Hierarchy.field_le _ _) (measurable_pi_apply u).comap_le
    (noise_indep u).symm
  refine relative_of_innovation (away_le u)
    ((MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le).trans measurable_snd.comap_le)
    hp.comap_le hi.symm ?_
  let _ := (keyInfo u).comap Prod.snd ⊔ observed (back u ∘ fresh K a)
  have hu : Measurable (fun z : L × Noise d => z.2 u) := by
    apply measurable_iff_comap_le.mpr
    exact le_trans (show _ ≤ (keyInfo u).comap Prod.snd by rw [keyInfo,coordinate,comap_comp]; exact le_rfl)
      le_sup_left
  have ht : Measurable (back u ∘ fresh K a) := measurable_iff_comap_le.mpr le_sup_right
  apply measurable_iff_comap_le.mp
  simp only [fresh,Function.comp_def,refresh_apply K _ u,ite_eq_right h]
  exact (K.md _).comp (ht.prodMk hu)

def rekey (x : Full d X × Noise d) (u : Node d) : unitInterval :=
  if origin u then x.2 u else K.inverse (support u) (x.1 u,x.2 u)

omit m in
theorem rekey_meas : Measurable (rekey K) := by
  apply Measurable.of_eval
  intro u
  by_cases h : origin u
  · simp only [rekey,ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  simp only [rekey,ite_eq_right h]
  exact (K.mi _).comp (((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd))

abbrev updated (a : L → Cell (Face d) X) :=
  rekey K ∘ Prod.map (fresh K a) id

theorem updated_meas (ha : Measurable a) : Measurable (updated K a) :=
  (rekey_meas K).comp ((fresh_meas K ha).prodMap measurable_id)

end Szemeredi.Seeds.Grid
