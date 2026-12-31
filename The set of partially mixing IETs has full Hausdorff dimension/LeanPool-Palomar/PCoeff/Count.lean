module

public import PCoeff.Deficit
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A real-valued counting bound with overlapping exceptional positions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]


theorem count_bound {S : Set X} {E : ℕ → Set X} {A B C H : ℝ}
    (hS : MeasurableSet S) (hE : ∀ i, MeasurableSet (E i))
    (n : ℕ) (hc : 0 ≤ C) (h : ∀ i, μ.real (E i) ≤ H)
    (hcnt : ∀ x, S.indicator (fun _ ↦ A) x ≤ B +
      ∑ i ∈ Finset.range n, (E i).indicator (fun _ ↦ C) x) :
    μ.real S * A ≤ B + n*(H*C) := by
  have hi : ∀ i ∈ Finset.range n, Integrable ((E i).indicator (fun _ ↦ C)) μ :=
    fun i _ ↦ (integrable_const C).indicator (hE i)
  have hs := (integrable_const (μ := μ) A).indicator hS
  have he := integral_mono hs ((integrable_const B).add (integrable_finsetSum _ hi)) hcnt
  simp only [Pi.add_apply] at he
  rw [integral_indicator_const A hS,smul_eq_mul,
      integral_add (integrable_const B) (integrable_finsetSum _ hi),
      integral_finsetSum _ hi,integral_const,probReal_univ,one_smul] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_indicator_const _ (hE i),smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h i) hc

end Rare
end PMix.Fixed
