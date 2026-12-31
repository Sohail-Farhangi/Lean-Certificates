module

public import PMix.SingularSlice

/-! # Escape forces every past limit to see a positive distance -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix.PastCoupling

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
  {ρ : CouplingSpace} {d : ℕ → X → ℝ}

theorem full_of_diagonal (L : PastCoupling m ρ d) {E : Set X} (he : MeasurableSet E)
    (hh : PersistentEscape m E d) {P : ProbabilityMeasure PastState} (hl : PastLimit L.laws P)
    (hz : (P : Measure PastState) (univ ×ˢ Ioi 0) = 0) : 1 ≤ m.real E := by
  rw [← probReal_univ (μ := m)]
  refine hh.mass_bound L.measurable le_rfl he ?_
  intro ε δ hε hd N
  have h0 : (P : Measure PastState) (univ ×ˢ Ici ε) = 0 :=
    measure_mono_null (prod_mono subset_rfl (Ici_subset_Ioi.mpr hε)) hz
  obtain ⟨i,hi,h⟩ := hl.rare (isClosed_univ.prod isClosed_Ici) h0 hd N
  refine ⟨i,hi,?_⟩
  rw [← L.src.measureReal_preimage (measurableSet_le measurable_const
    (L.measurable i)).nullMeasurableSet]
  rw [measureReal_def,L.laws_apply _ (MeasurableSet.univ.prod measurableSet_Ici)] at h
  refine lt_of_le_of_lt ?_ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun p hp ↦ ⟨mem_univ p.2,hp⟩

end PMix.PastCoupling
