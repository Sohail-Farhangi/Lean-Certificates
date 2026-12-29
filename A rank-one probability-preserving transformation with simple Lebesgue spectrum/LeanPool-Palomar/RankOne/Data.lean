module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The finite approximation problem

An offset determines the position of a copy of the old tower within one
column. The polynomial for that column need only be close to the chosen
monomial after multiplication by 1 − z. Each error has a bound independent
of z. The bound on their sum will survive multiplication by the polynomial
of every earlier tower.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne
open Finset

/-- The coefficients on a subcolumn, before rounding. -/
def poly (M : ℕ) (u : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range M, u i * z^i

def sc (N : ℕ) : ℂ := 1/(Real.sqrt N : ℂ)

/-- Finite input. The first variable carries the offset, the second
the arithmetic progression. The error bound is independent of z. -/
structure Good (ε : ℝ) (M N : ℕ) where
  offset : Fin N → ℕ
  small : ∀ k, offset k < M
  model : Fin N → ℕ → ℂ
  loss : Fin N → ℝ
  bound : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
    ‖sc N * ∑ k : Fin N, poly M (model k) z * w^(k:ℕ)‖ ≤ 1+ε
  error : ∀ k, ∀ z : ℂ, ‖z‖ = 1 →
    ‖(1-z)*(z^(offset k)-poly M (model k) z)‖^2 ≤ loss k
  mean : (∑ k, loss k) ≤ N*ε

def FiniteInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in Filter.atTop, Nonempty (Good ε M N)

end RankOne
