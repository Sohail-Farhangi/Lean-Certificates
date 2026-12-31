module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup

/-! The two correlation conditions in the introduction, on the unit interval.
All transformations act on the real line with the measure supported on [0,1).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PMix

def μ : Measure ℝ := volume.restrict (Ico 0 1)

def corr (T : ℝ → ℝ) (A B : Set ℝ) (n : ℕ) : ℝ :=
  μ.real (A ∩ (T^[n]) ⁻¹' B)

def PM (T : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    α * μ.real A * μ.real B ≤ liminf (corr T A B) atTop

def PR (T : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
    ∀ A : Set ℝ, MeasurableSet A →
      β * μ.real A ≤ liminf (fun j ↦ corr T A A (q j)) atTop

end PMix
