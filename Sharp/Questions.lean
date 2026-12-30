module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-! # Section 5: statements of two questions (not assumed) -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

namespace Paper

/-- All nonempty finite sums of distinctly indexed terms. -/
def FS {r : ℕ} (x : Fin r → ℕ) : Finset ℕ :=
  (univ.filter fun F : Finset (Fin r) => F.Nonempty).image fun F => ∑ i ∈ F, x i

def IP₀ (B : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧ ∀ u ∈ FS x, u ∈ B

def increasingIP₀ (B : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧ StrictMono x ∧ ∀ u ∈ FS x, u ∈ B

def polyImage (p : Polynomial ℤ) (B : Set ℕ) : Set ℕ :=
  {k | ∃ n ∈ B, p.eval (n:ℤ) ≠ 0 ∧ k = (p.eval (n:ℤ)).natAbs}

def recurrent (R : Set ℕ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ r ∈ R, 0 < μ (A ∩ (T : X → X)^[r] '' A)

def integerIterate {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) : X → X :=
  if k < 0 then (T.symm : X → X)^[k.natAbs] else (T : X → X)^[k.natAbs]

def question52 (p : Polynomial ℤ) : Prop :=
  ∀ B : Set ℕ, IP₀ B → recurrent (polyImage p B)

def zelada14 (p : Polynomial ℤ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ c : ℝ, 0 < c ∧ ∀ B : Set ℕ, increasingIP₀ B →
        ∃ n ∈ B, c < μ.real (A ∩ integerIterate T (p.eval (n:ℤ)) ⁻¹' A)

end Paper

end Sharp
