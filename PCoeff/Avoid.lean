module

public import PCoeff.Recursion
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Avoidance events and first occurrences -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def avoid (E : ℕ → Set X) (n : ℕ) : Set X := {x | ∀ i < n, x ∉ E i}

variable {E : ℕ → Set X}

omit [MeasurableSpace X] in
@[simp] theorem avoid_zero (E : ℕ → Set X) : avoid E 0 = univ := by
  ext; simp [avoid]

omit [MeasurableSpace X] in
theorem avoid_succ (E : ℕ → Set X) (n : ℕ) : avoid E (n+1) = avoid E n \ E n := by
  ext x
  constructor
  · exact fun h ↦ ⟨fun i hi ↦ h i (by omega),h n (by omega)⟩
  · rintro ⟨h₁,h₂⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact h₁ i h
    · exact h₂

theorem avoid_meas (hE : ∀ i, MeasurableSet (E i)) (n : ℕ) : MeasurableSet (avoid E n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [avoid_succ]; exact MeasurableSet.inter ih (hE n).compl

theorem decrement (μ : Measure X) [IsProbabilityMeasure μ]
    (hE : ∀ i, MeasurableSet (E i)) (i : ℕ) :
    μ.real (avoid E i) - μ.real (avoid E (i+1)) = μ.real (avoid E i ∩ E i) := by
  have h : avoid E i \ avoid E (i+1) = avoid E i ∩ E i := by
    rw [avoid_succ]; tauto_set
  rw [← h, measureReal_sdiff (by rw [avoid_succ]; exact sdiff_subset) (avoid_meas hE _)]

end Rare
end PMix.Fixed
