module

public import NilBohr.MainTheorem

/-!
# Main results of Alweiss--Farhangi, arXiv:2610.16605v4

These public statements have no assumed main coloring theorem. They instantiate
the modular deductions in `Consequences.lean` with the proved Theorem 1.9.
`NilBohrRecurrent` is the paper's special-generalized-polynomial formulation;
see NilSystems and Separation for the dynamical implications and their assumptions.
-/

@[expose] public section

namespace NilBohr.Theorems

/-- Theorem 1.9: coefficient-uniform polychromatic approximation, with one
coloring fixed independently of the progression length. -/
theorem polychromaticApproximation : PolychromaticApproximation :=
  MainTheorem.polychromaticApproximation

/-- Theorem 1.7(i): every 2-large set is nil-Bohr recurrent in the arithmetic
sense of Definition 1.6. No main-theorem hypothesis remains. -/
theorem twoLarge_nilBohrRecurrent {S : Set ℕ} (hS : TwoLarge S) :
    NilBohrRecurrent S :=
  NilBohr.twoLarge_nilBohrRecurrent polychromaticApproximation hS

/-- Theorem 1.8: fixed-density Szemeredi-largeness implies nil-Bohr recurrence. -/
theorem densityLarge_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1) (hS : DensityLarge S δ) :
    NilBohrRecurrent S :=
  NilBohr.densityLarge_nilBohrRecurrent polychromaticApproximation hδpos hδone hS

/-- Theorem 1.8 with the ordinary real `limsup` definition of upper density
visible directly in the hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S :=
  NilBohr.densityLarge_limsup_nilBohrRecurrent
    polychromaticApproximation hδpos hδone hS

/-- Lemma 5.1: the approximation constant can be prescribed arbitrarily,
while the progression threshold remains uniform in the real coefficients. -/
theorem constant_bootstrap : ArbitrarilySmallPolychromaticApproximation :=
  NilBohr.constant_bootstrap polychromaticApproximation

/-- Corollary 1.11: restricting the common difference to the shrinking
special-polynomial neighborhood changes the finite extremal number by at
most a factor `1+ε`, uniformly in the coefficients and finite ambient set. -/
theorem szemeredi_number_comparison
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) :=
  NilBohr.szemeredi_number_comparison polychromaticApproximation ε c hε hc m D hm hD

end NilBohr.Theorems
