module
public import Szemeredi.ArrayRenew

/-! # The regenerated node keys are uniform over the larger past -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X L : Type} [MeasurableSpace X] [m : MeasurableSpace L]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {a : L → Cell (Face d) X} {ξ : Measure L} [IsProbabilityMeasure ξ]

abbrev dataLaw (d : ℕ) (ξ : Measure L) := ξ.prod (noise (Node d))
abbrev postLaw (d : ℕ) (ξ : Measure L) := (dataLaw d ξ).prod (noise (Node d))

variable [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving a ξ (ω : Measure (Cell (Face d) X)))
include h ha

theorem node_cell {u : Node d} (hu : ¬ origin u) :
    MeasurePreserving (fun z => fresh K a z ∘ cell (address u)) (dataLaw d ξ)
      (ρ : Measure (Cell (Face d) X)) := by
  have hh : address u ≠ 0 := by
    intro he
    have ht := cell_address u
    rw [he] at ht
    exact hu (ht ▸ origin_zero _)
  exact (projection_off K h _ hh).comp (fresh_mp K h ha)

theorem post_node {u : Node d} (hu : ¬ origin u) :
    MeasurePreserving (fun z => (back u (fresh K a z.1),updated K a z u)) (postLaw d ξ)
      (((dataLaw d ξ).map (back u ∘ fresh K a)).prod volume) := by
  have hc := node_cell K h ha hu
  have hm := hc.prod (measurePreserving_eval_infinitePi
    (fun _ : Node d => (volume : Measure unitInterval)) u)
  have he : (dataLaw d ξ).map (back u ∘ fresh K a) =
      (ρ : Measure (Cell (Face d) X)).map (Graph.Hierarchy.below (support u)) := by
    rw [← hc.map_eq,Measure.map_map (Graph.Hierarchy.below_meas _) hc.measurable]
    rfl
  rw [he]
  have hr := (K.uniformity (support u)).comp hm
  simp only [Function.comp_def,Prod.map,cell_address] at hr
  simp only [updated,rekey,Function.comp_apply,Prod.map,ite_eq_right hu,id_eq]
  exact hr

theorem post_factor (u : Node d) {B : Set (L × Noise d)}
    (hb : MeasurableSet[m.prod (otherInfo u)] B) {D : Set unitInterval} (hd : MeasurableSet D) :
    postLaw d ξ ((fun z => updated K a z u) ⁻¹' D ∩ Prod.fst ⁻¹' B) =
      volume D * dataLaw d ξ B := by
  by_cases hu : origin u
  · simp only [updated,rekey,Function.comp_apply,Prod.map,ite_eq_left hu,id_eq]
    let C : Set (Noise d) := (fun v => v u) ⁻¹' D
    have he : ((fun z : (L × Noise d) × Noise d => z.2 u) ⁻¹' D ∩ Prod.fst ⁻¹' B) = B ×ˢ C :=
      Set.ext fun _ => and_comm
    have hc : noise (Node d) C = volume D :=
      (measurePreserving_eval_infinitePi (fun _ : Node d => (volume : Measure unitInterval)) u).measure_preimage
        hd.nullMeasurableSet
    rw [he,postLaw,Measure.prod_prod,hc,mul_comm]
  have hm := fresh_meas K ha.measurable
  apply (fresh_relative K ξ ha.measurable u hu).innovation
    ((measurable_pi_apply u).comp hm).comap_le (away_le u)
    ((back_meas u).comp hm) _ (post_node K h ha hu) hb hd
  intro v
  simp only [updated,rekey,Function.comp_apply,Prod.map,ite_eq_right hu,id_eq]
  exact (K.mi _).comp ((measurable_iff_comap_le.mpr le_rfl).prodMk measurable_const)

theorem recover_key {u : Node d} (hu : ¬ origin u) :
    ∀ᵐ z ∂postLaw d ξ, K.draw (support u) (back u (fresh K a z.1),updated K a z u) =
      fresh K a z.1 u := by
  have hm := (node_cell K h ha hu).prod (measurePreserving_eval_infinitePi
    (fun _ : Node d => (volume : Measure unitInterval)) u)
  filter_upwards [hm.quasiMeasurePreserving.ae (K.reconstruct (support u))] with z hz
  simp only [Prod.map,Function.comp_apply,cell_address] at hz
  simp only [updated,rekey,Function.comp_apply,Prod.map,ite_eq_right hu,id_eq]
  exact hz

theorem recover_grid :
    ∀ᵐ z ∂postLaw d ξ, fresh K a (z.1.1,updated K a z) = fresh K a z.1 := by
  have ht : ∀ u : Node d, ∀ᵐ z ∂postLaw d ξ, ¬ origin u →
      K.draw (support u) (back u (fresh K a z.1),updated K a z u) = fresh K a z.1 u := by
    intro u
    by_cases hu : origin u
    · exact Eventually.of_forall fun _ hn => False.elim (hn hu)
    exact (recover_key K h ha hu).mono fun _ he _ => he
  filter_upwards [ae_all_iff.mpr ht] with z hz
  funext u
  induction u using (node_wf d).induction with
  | h u ih =>
    by_cases hu : origin u
    · simp only [fresh,Function.comp_apply,refresh_apply K _ u,ite_eq_left hu]
      rfl
    refine Eq.trans ?_ (hz u hu)
    simp only [fresh,Function.comp_apply,refresh_apply K _ u,ite_eq_right hu]
    exact congrArg (K.draw (support u)) (Prod.ext (funext fun i => ih _ (child_lt u i)) rfl)

end Szemeredi.Seeds.Grid
