module
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Hahn cuts for conditional densities on a sub-sigma-algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} {F : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B D : Set X} {δ : ℝ}

structure Split (μ : Measure X) (A : Set X) (δ : ℝ) (F : MeasurableSpace X)
    (D : Set X) : Prop where
  meas : MeasurableSet[F] D
  low : ∀ C, MeasurableSet[F] C → C ⊆ D → μ.real (C ∩ A) ≤ δ * μ.real C
  high : ∀ C, MeasurableSet[F] C → C ⊆ Dᶜ → δ * μ.real C ≤ μ.real (C ∩ A)

theorem split (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X)
    (hδ : 0 ≤ δ) (h : F ≤ mX) : ∃ D, Split μ A δ F D := by
  let ν : @Measure X F := (ENNReal.ofReal δ • μ).trim h
  let ρ := (μ.restrict A).trim h
  have hf : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [trim_measurableSet_eq h MeasurableSet.univ,Measure.smul_apply,smul_eq_mul]
    finiteness
  obtain ⟨D,hd,hl,hh⟩ := hahn_decomposition ν ρ
  have he (C : Set X) (hc : MeasurableSet[F] C) : (ν C).toReal = δ * μ.real C := by
    unfold ν
    rw [trim_measurableSet_eq h hc,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ,measureReal_def]
  have hr (C : Set X) (hc : MeasurableSet[F] C) : (ρ C).toReal = μ.real (C ∩ A) := by
    unfold ρ
    rw [trim_measurableSet_eq h hc,Measure.restrict_apply (h C hc),measureReal_def]
  refine ⟨D,hd,fun C hc hs => ?_,fun C hc hs => ?_⟩
  · rw [← hr _ hc,← he _ hc]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hl C hc hs)
  rw [← hr _ hc,← he _ hc]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hh C hc hs)

end Katznelson.TailBound
end
