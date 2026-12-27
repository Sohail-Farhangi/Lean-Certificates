module
public import Szemeredi.ArrayRecover
public import Szemeredi.ArrayCylinder

/-! # Joint preservation of hidden draws over arbitrary retained marks -/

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

abbrev Post (d : ℕ) (L : Type) := (L × Noise d) × Noise d

def swapDraw (u : Node d) (x : Post d L × Noise d) : Post d L :=
  (x.1.1,Independent.cut {u} (x.1.2,x.2))

theorem swapDraw_mp (u : Node d) : MeasurePreserving (swapDraw (L := L) u)
    ((postLaw d ξ).prod (noise _)) (postLaw d ξ) :=
  ((MeasurePreserving.id _).prod (Independent.cut_mp (independent_fields _) {u})).comp
    (measurePreserving_prodAssoc _ _ _)

omit m in
theorem updated_swap (u i : Node d) (x : Post d L) (v : Noise d) :
    updated K a (swapDraw u (x,v)) i =
      updated K a (if i = u then x else (x.1,v)) i := by
  by_cases h : i = u <;> simp [updated,rekey,swapDraw,Independent.cut,h]

theorem updated_section (ha : Measurable a) {u i : Node d} (hne : ¬ u ≤ i) (v : Noise d) :
    Measurable[m.prod (otherInfo u),_] (fun z => updated K a (z,v) i) := by
  by_cases h : origin i
  · simp only [updated,Function.comp_apply,rekey,ite_eq_left h]
    exact measurable_const
  simp only [updated,Function.comp_apply,rekey,ite_eq_right h]
  exact (K.mi _).comp ((fresh_away K ha hne).prodMk measurable_const)

variable [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving a ξ (ω : Measure (Cell (Face d) X)))
include h ha

theorem updated_factor (u : Node d) {D : Set unitInterval} {E : Set (Post d L)}
    (hd : MeasurableSet D) (he : MeasurableSet E)
    (hsection : ∀ v : Noise d,
      MeasurableSet[m.prod (otherInfo u)] ((fun z => (z,v)) ⁻¹' E))
    (hstable : ∀ z v, swapDraw u (z,v) ∈ E ↔ (z.1,v) ∈ E) :
    postLaw d ξ ((fun z => updated K a z u) ⁻¹' D ∩ E) = volume D * postLaw d ξ E := by
  have hD : MeasurableSet ((fun z => updated K a z u) ⁻¹' D) := ((measurable_pi_apply u).comp (updated_meas K ha.measurable)) hd
  have hmp := swapDraw_mp (ξ := ξ) u
  rw [← hmp.measure_preimage (hD.inter he).nullMeasurableSet,
    Measure.prod_apply_symm (hmp.measurable (hD.inter he)), Measure.prod_apply_symm he,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right he)]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  let B := (fun z => (z,v)) ⁻¹' E
  let C := (fun z => updated K a z u) ⁻¹' D
  have heq : (fun z => (z,v)) ⁻¹' (swapDraw u ⁻¹' (C ∩ E)) = C ∩ Prod.fst ⁻¹' B := by
    ext z
    refine and_congr ?_ (hstable z v)
    change updated K a (swapDraw u (z,v)) u ∈ D ↔ updated K a z u ∈ D
    rw [updated_swap,ite_eq_left rfl]
  exact (congrArg (postLaw d ξ) heq).trans (post_factor K h ha u (hsection v) hd)

theorem updated_cylinder (s : Finset (Node d)) (D : Node d → Set unitInterval)
    (hd : ∀ i ∈ s, MeasurableSet (D i)) {B : Set L} (hb : MeasurableSet B) :
    postLaw d ξ ((⋂ i ∈ s, (fun z => updated K a z i) ⁻¹' D i) ∩
      (fun z => z.1.1) ⁻¹' B) = (∏ i ∈ s, volume (D i)) * ξ B := by
  induction s using Finset.eraseInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
      exact (measurePreserving_fst.comp measurePreserving_fst).measure_preimage hb.nullMeasurableSet
    obtain ⟨j,hj,hmax⟩ := s.exists_maximal hne
    let t := s.erase j
    have ht : ∀ i ∈ t, MeasurableSet (D i) := fun i hi => hd i (Finset.mem_of_mem_erase hi)
    have hnot : ∀ i ∈ t, ¬ j ≤ i :=
      fun i hi hji => (Finset.mem_erase.mp hi).1
        (le_antisymm (hmax (Finset.mem_of_mem_erase hi) hji) hji)
    rw [← Finset.insert_erase hj, Finset.set_biInter_insert, Finset.prod_insert (Finset.notMem_erase _ _),
      inter_assoc,mul_assoc,← ih j hj ht]
    apply updated_factor K h ha j (hd _ hj)
    · exact (MeasurableSet.biInter t.countable_toSet (fun i hi =>
        (measurable_pi_apply i).comp (updated_meas K ha.measurable) (ht _ hi))).inter
          (measurable_fst.comp measurable_fst hb)
    · intro v
      simp only [preimage_inter,preimage_iInter]
      let _ := otherInfo j
      exact (MeasurableSet.biInter t.countable_toSet fun i hi =>
        updated_section K ha.measurable (hnot i hi) v (ht i hi)).inter (measurable_fst hb)
    intro z v
    refine and_congr ?_ Iff.rfl
    simp only [mem_iInter,mem_preimage]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [updated_swap,ite_eq_right (Finset.mem_erase.mp hi).1]

end Szemeredi.Seeds.Grid
