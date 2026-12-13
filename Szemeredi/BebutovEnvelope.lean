module

public import Szemeredi.BebutovComplex

/-! # The Björklund–Fish definition and Theorem 2.11 -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Szemeredi.Envelope Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Bebutov

variable {G : Type*} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    (D : Set G)

def exactValues : Set ℝ :=
  {r | ∃ ν : ProbabilityMeasure (exactOrbit D),
    (∀ s, MeasurePreserving (move D s) (ν : Measure _) ν) ∧
    (ν : Measure _).real (incl D ⁻¹' hit D) = r}

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem exactValues_eq : exactValues D = npValues D := by
  ext r
  have hm := (incl_continuous D).measurable
  constructor
  · rintro ⟨ν,hν,rfl⟩
    refine ⟨ν.map (incl D),fun s => ⟨(continuous_shift D s).measurable,?_⟩,?_,?_⟩
    · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_shift D s).measurable hm]
      change (ν : Measure _).map (incl D ∘ move D s) = _
      rw [← Measure.map_map hm (move_continuous D s).measurable,(hν s).map_eq]
    · rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hm.aemeasurable
        (measurable_subtype_coe (exactOrbit_closed D).measurableSet)]
      exact Eventually.of_forall fun x => x.prop
    rw [measureReal_def,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hm (hit_clopen D).isOpen.measurableSet]
    rfl
  rintro ⟨μ,hi,hs,rfl⟩
  obtain ⟨ν,he,hν⟩ := law_of_supported D μ hi hs
  refine ⟨ν,hν,?_⟩
  rw [← he,measureReal_def,measureReal_def,Measure.map_apply hm (hit_clopen D).isOpen.measurableSet]

theorem maximum (h : (meanValues D).Nonempty) :
    IsGreatest (meanValues D) (nonparadoxical D) ∧
    IsGreatest (exactValues D) (nonparadoxical D) := by
  have he : meanValues D = exactValues D := (meanValues_eq D).trans (exactValues_eq D).symm
  rw [he] at h
  obtain ⟨_,ν,hν,_⟩ := h
  obtain ⟨μ,hμ,hmax,_⟩ := exists_ergodic_maximizer (move D) (move_continuous D)
    (incl D ⁻¹' hit D) ((hit_clopen D).preimage (incl_continuous D)) ⟨ν,hν⟩
  let r := (μ : Measure _).real (incl D ⁻¹' hit D)
  have hr : IsGreatest (exactValues D) r := by
    refine ⟨⟨μ,hμ,rfl⟩,?_⟩
    rintro _ ⟨ω,hω,rfl⟩
    exact hmax ω hω
  have h' : IsGreatest (insert 0 (meanValues D)) r := by
    rw [he]
    refine ⟨mem_insert_of_mem _ hr.1,?_⟩
    rintro a (rfl | ha)
    · exact measureReal_nonneg
    exact hr.2 ha
  rw [nonparadoxical,h'.csSup_eq,he]
  exact ⟨hr,hr⟩

omit [Countable G] in
theorem no_means (h : meanValues D = ∅) : nonparadoxical D = 0 := by
  simp [nonparadoxical,h]

theorem maximum_subset (B : Set G) :
    IsGreatest {r | ∃ D ⊆ B, nonparadoxical D = r} (dmp B) := by
  simp only [nonparadoxical_eq]
  exact envelope_max B

theorem supremum_subset (B : Set G) :
    dmp B = sSup {r | ∃ D ⊆ B, nonparadoxical D = r} :=
  (maximum_subset B).csSup_eq.symm

theorem least_majorant (f : Set G → ℝ) (hm : Monotone f)
    (hf : ∀ D, nonparadoxical D ≤ f D) (B : Set G) : dmp B ≤ f B :=
  least_monotone_majorant f hm (fun D => (nonparadoxical_eq D).ge.trans (hf D)) B

theorem strong_iff (B : Set G) :
    0 < dmp B ↔ ∃ D ⊆ B, ∃ r ∈ meanValues D, 0 < r := by
  simp only [meanValues_eq]
  exact positive_iff B

theorem attained_by_mean (B : Set G) :
    ∃ D ⊆ B, ∃ m : ComplexMean G, InvariantOnAlgebra D m ∧
      m.M (embed (ind D)) = dmp B ∧ nonparadoxical D = dmp B := by
  obtain ⟨D,hD,hv,he⟩ := envelope_attained B
  rw [← meanValues_eq] at hv
  obtain ⟨m,hm,h⟩ := hv
  exact ⟨D,hD,m,hm,h,(nonparadoxical_eq D).trans he⟩

end Szemeredi.Bebutov
