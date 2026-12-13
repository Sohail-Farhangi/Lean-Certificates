module
public import Szemeredi.ArrayKeys
public import Mathlib.Order.Preorder.Finite

/-! # Independence by removal of a maximal node -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Hierarchy

open Seeds ProbabilityTheory

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y] [Fintype J]
  {ρ ω : ProbabilityMeasure (Cell J Y)}

theorem uniform_indep (J : Type) [Fintype J] :
    iIndep (Independent.factor (fun _ : J => unitInterval)) (uniform J) :=
  (iIndepFun_pi (μ := fun _ : J => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => aemeasurable_id)).iIndep

def splice (j : J) (z : World J Y × Aux J) : World J Y :=
  (z.1.1,Independent.cut {j} (z.1.2,z.2))

omit [PartialOrder J] in
theorem splice_mp (ρ : ProbabilityMeasure (Cell J Y)) (j : J) :
    MeasurePreserving (splice j) ((extended ρ).prod (uniform J)) (extended ρ) :=
  ((MeasurePreserving.id _).prod (Independent.cut_mp (uniform_indep J) {j})).comp
    (measurePreserving_prodAssoc _ _ _)

variable (K : Keys ρ)

abbrev Keys.info (j : J) := observed (K.key j)

omit [Fintype J] in
theorem Keys.info_le (j : J) : K.info j ≤ (inferInstance : MeasurableSpace (World J Y)) :=
  (K.meas j).comap_le

omit [Fintype J] in
open scoped Classical in
theorem Keys.fix {i j : J} {D : Set (World J Y)} (hD : MeasurableSet[K.info i] D)
    (z : World J Y) (u : Aux J) :
    (splice j (z,u) ∈ D ↔
      (if i = j then z else (z.1,u)) ∈ D) := by
  obtain ⟨A,_,rfl⟩ := measurableSet_comap.mp hD
  by_cases h : i = j <;> simp [splice, key, Independent.cut, h]

omit [Fintype J] in
theorem Keys.section_meas {i j : J} (hne : ¬ j ≤ i) {D : Set (World J Y)}
    (hD : MeasurableSet[K.info i] D) (v : Aux J) :
    MeasurableSet[field Y {r | ¬ j ≤ r}] ((fun z => (z,v)) ⁻¹' D) := by
  obtain ⟨A,ha,rfl⟩ := measurableSet_comap.mp hD
  have hm : Measurable[field Y {r | ¬ j ≤ r}] (fun z : Cell J Y => z i) :=
    measurable_iff_comap_le.mpr (le_localField (coordinate Y) (show i ∈ {r | ¬ j ≤ r} from hne))
  exact (K.mi i).comp (hm.prodMk (measurable_const (a := v i))) ha

theorem Keys.factor_rest (h : Hierarchy ρ ω) {j : J} {D E : Set (World J Y)}
    (hd : MeasurableSet[K.info j] D) (he : MeasurableSet E)
    (hsection : ∀ v : Aux J,
      MeasurableSet[field Y {i | ¬ j ≤ i}] ((fun z => (z,v)) ⁻¹' E))
    (hstable : ∀ z u, splice j (z,u) ∈ E ↔ (z.1,u) ∈ E) :
    extended ρ (D ∩ E) = extended ρ D * extended ρ E := by
  have hD := K.info_le j _ hd
  have hmp := splice_mp ρ j
  rw [← hmp.measure_preimage (hD.inter he).nullMeasurableSet,
    Measure.prod_apply_symm (hmp.measurable (hD.inter he)),
    Measure.prod_apply_symm he,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right he)]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  let B := (fun z => (z,v)) ⁻¹' E
  have heq : (fun z => (z,v)) ⁻¹' (splice j ⁻¹' (D ∩ E)) = D ∩ Prod.fst ⁻¹' B := by
    ext z
    exact and_congr ((K.fix (j := j) hd z v).trans (by simp)) (hstable z v)
  obtain ⟨A,hA,rfl⟩ := measurableSet_comap.mp hd
  have hk : MeasurePreserving (K.key j) (extended ρ) volume :=
    measurePreserving_snd.comp (K.pair j)
  simp only
  rw [heq, K.factor h j (hsection v) hA,hk.measure_preimage hA.nullMeasurableSet]

theorem Keys.independent (h : Hierarchy ρ ω) : iIndep K.info (extended ρ) := by
  classical
  apply (iIndep_iff _ _).mpr
  intro s D
  induction s using Finset.eraseInduction with
  | _ s ih =>
    intro hd
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨j,hj,hmax⟩ := s.exists_maximal hne
    let t := s.erase j
    have ht : ∀ i ∈ t, MeasurableSet[K.info i] (D i) :=
      fun i hi => hd i (Finset.mem_of_mem_erase hi)
    have hnot : ∀ i ∈ t, ¬ j ≤ i :=
      fun i hi hji => (Finset.mem_erase.mp hi).1
        (le_antisymm (hmax (Finset.mem_of_mem_erase hi) hji) hji)
    have hI := ih j hj ht
    rw [← Finset.insert_erase hj, Finset.set_biInter_insert,
      Finset.prod_insert (Finset.notMem_erase _ _),← hI]
    refine K.factor_rest h (hd _ hj)
      (MeasurableSet.biInter t.countable_toSet (fun i hi => K.info_le _ _ (ht i hi))) ?_ ?_
    · intro v
      simp only [preimage_iInter]
      exact MeasurableSet.biInter t.countable_toSet fun i hi => K.section_meas (hnot _ hi) (ht i hi) v
    intro z u
    simp only [mem_iInter]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [K.fix (ht _ hi),ite_eq_right (Finset.mem_erase.mp hi).1]

end Szemeredi.Graph.Hierarchy
