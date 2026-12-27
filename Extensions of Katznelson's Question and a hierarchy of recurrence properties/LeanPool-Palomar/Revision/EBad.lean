module
public import Revision.ERun

/-! Disjointizing a window from right to left preserves the low conditional density bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B : Set X} {δ : ℝ}

variable {F : ℕ → MeasurableSpace X} {D : ℕ → Set X}

structure Bad (μ : Measure X) (A : Set X) (δ : ℝ)
    (F : ℕ → MeasurableSpace X) (D : ℕ → Set X) : Prop where
  below : ∀ i, F i ≤ mX
  anti : Antitone F
  meas : ∀ i, MeasurableSet[F i] (D i)
  low : ∀ i C, MeasurableSet[F i] C → C ⊆ D i → μ.real (C ∩ A) ≤ δ * μ.real C

namespace Bad
variable (h : Bad μ A δ F D)
include h

omit [IsProbabilityMeasure μ] in
theorem run_meas (i k : ℕ) : MeasurableSet[F i] (run D i k) := by
  induction k generalizing i with
  | zero => exact h.meas _
  | succ k ih =>
    rw [run]
    exact (h.meas i).union (h.anti (Nat.le_succ i) _ (ih _))

theorem run_low (ha : MeasurableSet A) (i k : ℕ) :
    μ.real (run D i k ∩ A) ≤ δ * μ.real (run D i k) := by
  induction k generalizing i with
  | zero => exact h.low _ _ (h.meas i) Set.Subset.rfl
  | succ k ih =>
    let E := run D (i+1) k
    have ht : MeasurableSet[F i] E := h.anti (Nat.le_succ i) _ (h.run_meas _ _)
    have he := h.below i _ ht
    have hh := h.low i _ ((h.meas i).diff ht) Set.sdiff_subset
    have hm : run D i (k+1) = (D i \ E) ∪ E := by rw [run]; unfold E; grind
    rw [hm,Set.union_inter_distrib_right,measureReal_union (by grind) (he.inter ha),
        measureReal_union (by grind) he,mul_add]
    exact add_le_add hh (ih _)
end Bad

end Katznelson.TailBound
end
