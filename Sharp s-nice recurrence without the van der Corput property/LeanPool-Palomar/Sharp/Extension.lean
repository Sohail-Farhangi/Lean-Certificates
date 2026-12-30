module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # A countable extension theorem via compactness of couplings -/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Sharp

open scoped ENNReal
variable {G : Type} [Countable G]

/-- Uniform tightness of every coupling of the prescribed one-dimensional law. -/
theorem tight_coordinates (m : Measure ℝ) [IsFiniteMeasure m] :
    IsTightMeasureSet {ν : Measure (G → ℝ) | ∀ g, ν.map (fun x => x g) = m} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' G
  have h (g : G) : ∃ K : Set ℝ, IsCompact K ∧ m Kᶜ ≤ δ g := by
    obtain ⟨K,hk,hk'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := m)) (δ g) (by exact_mod_cast hδ g)
    exact ⟨K,hk,hk' m (mem_singleton _)⟩
  choose K hk hk' using h
  refine ⟨_,isCompact_pi_infinite (X := fun _ => ℝ) hk,?_⟩
  intro ν hν
  have hh : ({x : G → ℝ | ∀ g, x g ∈ K g}ᶜ : Set (G → ℝ)) =
      ⋃ g, (fun x : G → ℝ => x g) ⁻¹' (K g)ᶜ := by ext; simp
  rw [hh]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans hδ'.le)
  intro g
  rw [← Measure.map_apply (measurable_pi_apply g) (hk g).isClosed.measurableSet.compl, hν g]
  exact hk' g

theorem extend_marginals (m : Measure ℝ) [IsFiniteMeasure m]
    (P : ∀ J : Finset G, ProbabilityMeasure (J → ℝ))
    (h : ∀ I : Finset G, ∃ ν : ProbabilityMeasure (G → ℝ),
      (∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = m) ∧
      ∀ J ⊆ I, ν.map (J.restrict (π := fun _ => ℝ)) = P J) :
    ∃ ν : ProbabilityMeasure (G → ℝ), ∀ J : Finset G,
      ν.map (J.restrict (π := fun _ => ℝ)) = P J := by
  classical
  let S := {ν : ProbabilityMeasure (G → ℝ) |
    ∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = m}
  have hc : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (tight_coordinates (G := G) m).subset
    rintro _ ⟨ν,hν,rfl⟩
    exact hν
  let C := fun J : Finset G => {ν : ProbabilityMeasure (G → ℝ) |
    ν.map (J.restrict (π := fun _ => ℝ)) = P J}
  have hcl (J : Finset G) : IsClosed (C J) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (J.continuous_restrict (A := fun _ => ℝ)))
      continuous_const
  have hf (s : Finset (Finset G)) : (closure S ∩ ⋂ J ∈ s, C J).Nonempty := by
    obtain ⟨ν,hν,hν'⟩ := h (s.biUnion id)
    refine ⟨ν,subset_closure hν,mem_iInter₂.mpr fun J hJ => hν' _ ?_⟩
    exact fun g hg => Finset.mem_biUnion.mpr ⟨J,hJ,hg⟩
  obtain ⟨ν,_,hν⟩ := hc.inter_iInter_nonempty C hcl hf
  exact ⟨ν,fun J => mem_iInter.mp hν J⟩

end Sharp
