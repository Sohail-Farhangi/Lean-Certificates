module
public import Szemeredi.ArrayClosure

/-!
# Boolean cylinders and rational tables

These are used both on the physical space and on the compact space
of the limiting lists. Equalities are literal equalities of tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Table

variable {α Ω : Type*} (v : α → Ω → Bool)

def event (i : α) : Set Ω := {x | v i x = true}

def gate (P : Finset α) : Set Ω := ⋂ i ∈ P, event v i

def row (P : Finset α) (x : Ω) : P → Bool := fun i => v i.val x

def table (P : Finset α) (q : (P → Bool) → ℚ) : Ω → ℝ :=
  fun x => q (row v P x)

def score (A P : Finset α) (q : (P → Bool) → ℚ) (D : Finset α) : Ω → ℝ :=
  (gate v D).indicator (bit (gate v A) - table v P q)

abbrev generated (G : Set α) := generateFrom (event v '' G)

theorem event_meas {G : Set α} {i : α} (hi : i ∈ G) :
    MeasurableSet[generated v G] (event v i) :=
  measurableSet_generateFrom (mem_image_of_mem _ hi)

theorem gate_meas {G : Set α} {P : Finset α} (h : (P : Set α) ⊆ G) :
    MeasurableSet[generated v G] (gate v P) :=
  P.measurableSet_biInter fun _ hi => event_meas v (h hi)

theorem gate_generators {G : Set α} {A : Set Ω}
    (h : A ∈ finiteMeets (event v '' G)) : ∃ P : Finset α, (P : Set α) ⊆ G ∧ A = gate v P := by
  classical
  obtain ⟨C,hC,hf,rfl⟩ := h
  obtain ⟨D,hd,hf',rfl⟩ := (exists_subset_image_finite_and (f := event v)
    (s := G) (p := fun t => t = C)).mp ⟨C,hC,hf,rfl⟩
  refine ⟨hf'.toFinset, by simpa using hd, ?_⟩
  simp [gate, sInter_image]

theorem gate_preimage {Y : Type*} (g : Y → Ω) (P : Finset α) :
    g ⁻¹' gate v P = gate (fun i => v i ∘ g) P := by
  simp only [gate, preimage_iInter]; rfl

theorem congr_gate {w : α → Ω → Bool} {P : Finset α} (h : ∀ i ∈ P, v i = w i) :
    gate v P = gate w P := by
  ext x
  simp only [gate, event, mem_iInter, mem_ofPred_eq]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem congr_score {Y : Type*} {w : α → Y → Bool} (g : Y → Ω)
    {A P D : Finset α} (q : (P → Bool) → ℚ)
    (hA : ∀ i ∈ A, v i ∘ g = w i) (hP : ∀ i ∈ P, v i ∘ g = w i)
    (hD : ∀ i ∈ D, v i ∘ g = w i) :
    score v A P q D ∘ g = score w A P q D := by
  have he : ∀ x, row v P (g x) = row w P x :=
    fun x => funext fun i => congrFun (hP i.val i.prop) x
  have h₁ : g ⁻¹' gate v D = gate w D := (gate_preimage _ _ _).trans (congr_gate _ hD)
  have h₂ : g ⁻¹' gate v A = gate w A := (gate_preimage _ _ _).trans (congr_gate _ hA)
  ext x
  have hd : g x ∈ gate v D ↔ x ∈ gate w D := Set.ext_iff.mp h₁ x
  have ha : g x ∈ gate v A ↔ x ∈ gate w A := Set.ext_iff.mp h₂ x
  by_cases hd' : x ∈ gate w D
  · rw [Function.comp_apply, score, score, indicator_of_mem (hd.mpr hd'), indicator_of_mem hd',
      Pi.sub_apply, Pi.sub_apply]
    by_cases ha' : x ∈ gate w A
    · rw [bit, bit, indicator_of_mem (ha.mpr ha'), indicator_of_mem ha']
      simp only [table, he, Pi.one_apply]
    · rw [bit, bit, indicator_of_notMem (mt ha.mp ha'), indicator_of_notMem ha']
      simp only [table, he]
  · rw [Function.comp_apply, score, score, indicator_of_notMem (mt hd.mp hd'),
      indicator_of_notMem hd']

variable [MeasurableSpace Ω]

theorem measurable_table {P : Finset α} (q : (P → Bool) → ℚ)
    (h : ∀ i ∈ P, Measurable (v i)) : Measurable (table v P q) :=
  (measurable_of_finite (fun t => ((q t : ℚ) : ℝ))).comp
    (show Measurable (row v P) from Measurable.of_eval fun i => h i.val i.prop)

theorem integrable_table {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Finset α} (q : (P → Bool) → ℚ)
    (h : ∀ i ∈ P, Measurable (v i)) : Integrable (table v P q) μ := by
  obtain ⟨c,hc⟩ := (finite_range (fun t => |(q t : ℝ)|)).bddAbove
  apply (integrable_const c).mono' (measurable_table v q h).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hc (mem_range_self (f := fun t => |(q t : ℝ)|) (row v P x))

omit [MeasurableSpace Ω] in
theorem continuous_score [TopologicalSpace Ω] {A P D : Finset α}
    (q : (P → Bool) → ℚ) (h : ∀ i, Continuous (v i)) : Continuous (score v A P q D) := by
  have hc : ∀ C : Finset α, IsClopen (gate v C) := fun C =>
    isClopen_biInter_finset fun i _ => (isClopen_discrete ({true} : Set Bool)).preimage (h i)
  have ht : Continuous (table v P q) :=
    (continuous_of_discreteTopology (f := fun t => ((q t : ℚ) : ℝ))).comp
      (show Continuous (row v P) from continuous_pi fun i => h i.val)
  exact (hc D).continuous_indicator (((hc A).continuous_indicator continuous_one).sub ht)

end Szemeredi.Seeds.Table
