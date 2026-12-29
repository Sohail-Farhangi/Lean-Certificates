module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle

/-!
# Theorem 1.1, stated using only Mathlib

This statement-only comparison file is separate from the proof library.
The solution has the same theorem name and imports no part of the challenge.
The subspace H is characterized by the integral, U by pullback under the
inverse, and the multiplier by the coordinate on the circle. The last two conditions concern the same unitary U.
-/

@[expose] public section

namespace RankOne.Submission

open MeasureTheory Filter
open scoped Topology symmDiff

/-- An invertible ergodic rank-one probability transformation with
simple Lebesgue spectrum on the whole mean-zero space. -/
theorem theorem_1_1 :
  ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
  ∃ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (τ : Y ≃ᵐ Y),
    (∀ D : Set Y, MeasurableSet D → 0 < μ D →
      ∃ E : Set Y, MeasurableSet E ∧ E ⊆ D ∧ 0 < μ E ∧ μ E < μ D) ∧
    NullSingletonClass μ ∧
    MeasurePreserving τ μ μ ∧ MeasurePreserving τ.symm μ μ ∧ Ergodic τ μ ∧
    (∃ (h : ℕ → ℕ) (B : ℕ → Set Y),
      Tendsto h atTop atTop ∧
      (∀ n, 0 < h n ∧ MeasurableSet (B n) ∧ 0 < μ (B n)) ∧
      (∀ n, Pairwise (fun i j : Fin (h n) ↦
        Disjoint (τ^[i.val] '' B n) (τ^[j.val] '' B n))) ∧
      Tendsto (fun n ↦ μ.real (⋃ i : Fin (h n), τ^[i.val] '' B n)) atTop (𝓝 1) ∧
      ∀ D : Set Y, MeasurableSet D → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ J : Finset (Fin (h n)),
          μ.real (D ∆ (⋃ i ∈ J, τ^[i.val] '' B n)) < ε) ∧
    ∃ (H : Submodule ℂ (Lp ℂ 2 μ)) (U : H ≃ₗᵢ[ℂ] H)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle)),
      (∀ f : Lp ℂ 2 μ, f ∈ H ↔ (∫ y, f y ∂μ) = 0) ∧
      (∀ f : H, (U f : Lp ℂ 2 μ) =ᵐ[μ] (fun y ↦ (f : Lp ℂ 2 μ) (τ.symm y))) ∧
      (∀ f : H, W (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
        (fun z : Circle ↦ (z : ℂ) * W f z)) ∧
      ∃ (f : H) (b : HilbertBasis ℤ ℂ H), ∀ k : ℤ, (U ^ k) f = b k := by
  sorry

end RankOne.Submission
