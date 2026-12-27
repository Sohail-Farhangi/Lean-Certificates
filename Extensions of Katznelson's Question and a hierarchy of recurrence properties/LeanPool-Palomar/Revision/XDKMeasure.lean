module
public import Revision.XDKCharacter
public import Katznelson.Generator
public import Katznelson.Empirical

/-! The failure of k-fold recurrence is witnessed by an actual ergodic probability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper

theorem positive_for_minimal {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X ≃ₜ X) (hm : (action T).Minimal) (μ : ProbabilityMeasure X)
    (hi : (action T).InvariantLaw μ) {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) :
    0 < (μ : Measure X) U := by
  have cov : (⋃ i : ℤ, action T i ⁻¹' U) = Set.univ :=
    Set.eq_univ_of_forall fun x => mem_iUnion.mpr (hm x U ho hu)
  by_contra! h
  have hn : (μ : Measure X) (⋃ i : ℤ, action T i ⁻¹' U) = 0 := by
    apply measure_iUnion_null
    intro i
    rw [(hi i).measure_preimage ho.measurableSet.nullMeasurableSet]
    exact nonpos_iff_eq_zero.mp h
  rw [cov, measure_univ] at hn
  exact one_ne_zero hn

theorem ergodic_failure (s : ℕ) {α : ℝ} (ha : Irrational α) :
    ∃ μ : ProbabilityMeasure (Torus (s+1)),
      Ergodic (skewShift (s+1) α) (μ : Measure _) ∧
      0 < (μ : Measure _) (smallBox (s+1)) ∧
      ∀ n ∈ band (s+1) α, (μ : Measure _) {x | ∀ i ≤ s+1,
         (skewShift (s+1) α)^[i*n] x ∈ smallBox (s+1)} = 0 := by
  let T := skewShift (s+1) α
  have hm : (action T).Minimal := by
    intro x U ho hu
    obtain ⟨_,h,⟨n,rfl⟩⟩ := (every_orbit (s+1) ha x).inter_open_nonempty U ho hu
    exact ⟨n, by rw [at_nat]; exact h⟩
  obtain ⟨μ,he⟩ := (action T).ergodic_exists
  have he' := (ergodic_iff T μ).mp he
  obtain ⟨ho,hu,h⟩ := no_multiple s α
  refine ⟨μ,he',positive_for_minimal T hm μ he.1
    ho ⟨_,hu⟩,?_⟩
  intro n hn
  refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
  exact (h n hn ⟨x,hx⟩).elim

end Katznelson.Steps.Skew
end
