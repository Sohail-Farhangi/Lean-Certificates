module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Definitions for Alweiss--Farhangi, arXiv:2610.16605v4

These definitions use positive starting points and positive common differences.
The syntactic degree of a special generalized polynomial is the sum of its
positive exponents, including when one of its real coefficients is zero.

`PolychromaticApproximation` is the *statement* of Theorem 1.9, not an axiom.
`MainTheorem.polychromaticApproximation` proves it. The consequences file
keeps the deductions modular, and `Theorems.lean` discharges their hypotheses.
-/

@[expose] public section

noncomputable section

namespace NilBohr

/-- Distance to the nearest integer; mathlib's `round` breaks ties upward. -/
def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- A nonempty special generalized polynomial expression. -/
inductive SpecialGP where
  | atom (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
  | nest (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
      (tail : SpecialGP)

namespace SpecialGP

/-- The degree attached to the expression, not the minimal degree of its function. -/
def degree : SpecialGP → ℕ
  | atom _ w _ => w
  | nest _ w _ tail => w + tail.degree

/-- Evaluate the nested expression with nearest-integer rounding, ties upward. -/
def eval : SpecialGP → ℝ → ℝ
  | atom a w _, t => a * t ^ w
  | nest a w _ tail, t => a * t ^ w * (round (tail.eval t) : ℝ)

theorem degree_pos (P : SpecialGP) : 0 < P.degree := by
  cases P with
  | atom a w hw => exact hw
  | nest a w hw tail => exact Nat.add_pos_left hw tail.degree

/-- Multiplication of the outermost coefficient only. -/
def scale (q : ℝ) : SpecialGP → SpecialGP
  | atom a w hw => atom (q * a) w hw
  | nest a w hw tail => nest (q * a) w hw tail

@[simp] theorem degree_scale (q : ℝ) (P : SpecialGP) :
    (P.scale q).degree = P.degree := by
  cases P <;> rfl

@[simp] theorem eval_scale (q : ℝ) (P : SpecialGP) (t : ℝ) :
    (P.scale q).eval t = q * P.eval t := by
  cases P <;> simp only [scale, eval] <;> ring

end SpecialGP

/-- The indicated progression does not sample every color. -/
def OmitsColor {r : ℕ} (c : ℕ → Fin r) (a d k : ℕ) : Prop :=
  ∃ e : Fin r, ∀ j : ℕ, j < k → c (a + j * d) ≠ e

/-- Definition 1.2 with two colors and with positive differences. -/
def TwoLarge (S : Set ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin 2,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- The special-generalized-polynomial formulation of nil-Bohr recurrence
in Definition 1.6. This definition does not assert the external nilmanifold
characterization of Huang--Shao--Ye. -/
def NilBohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ d ∈ S ∧
      ∀ i : Fin m, integerDistance ((P i).eval (d : ℝ)) < ε

/-- Exact quantifier order of Theorem 1.9. In particular, `C` and `k₀` are
chosen before the coefficients, and the coloring is chosen before `k`.
The proposition is proved in `MainTheorem.lean`; defining it here does not
postulate it as an axiom. -/
def PolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ C / (k : ℝ) ^ (P i).degree

/-- Statement of Lemma 5.1: the approximation constant can be prescribed,
with a threshold still uniform in the coefficients. -/
def ArbitrarilySmallPolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ ε / (k : ℝ) ^ (P i).degree

/-- No nonconstant positive-start `k`-term progression is contained in `A`. -/
def APFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The restricted progression-free property in (1.3). -/
def RestrictedAPFree (A : Finset ℕ) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → d ∈ B →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The exact coloring implication used in the finite deletion argument. -/
def ColoringFor {r : ℕ} (c : ℕ → Fin r) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → OmitsColor c a d k → d ∈ B

/-- The finite extremal number `r_k(Ω)` from (1.2). -/
def extremalNumber (Ω : Finset ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => APFree A k).sup Finset.card

/-- The restricted finite extremal number `r_k(Ω;B)` from (1.3). -/
def restrictedExtremalNumber (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => RestrictedAPFree A B k).sup Finset.card

/-- The shrinking neighborhood `B_k(c)` in Corollary 1.11. -/
def approximationNeighborhood {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) ≤
    c / (k : ℝ) ^ (P i).degree}

/-- The epsilon--unbounded-subsequence definition of upper density at least
`δ`, using counts in the positive interval `{1,...,N}`. This formulation
avoids assigning a value to a `limsup` of an unbounded or empty sequence. -/
def UpperDensityAtLeast (A : Set ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      δ - ε ≤ ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The fixed-density Szemeredi-largeness used in Theorem 1.8. -/
def DensityLarge (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

end NilBohr
