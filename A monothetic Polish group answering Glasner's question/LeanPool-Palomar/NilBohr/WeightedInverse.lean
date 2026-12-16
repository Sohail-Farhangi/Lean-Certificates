module

public import NilBohr.CanonicalRepresentatives
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Inversion in the weighted polynomial class (Lemma 3.1)

The inverse is the finite geometric series in `1-A`. Strict upper triangularity
proves its termination; every summand obeys the original weighted degree bound.
Thus the inverse is polynomial, not merely a matrix of rational functions.
-/

@[expose] public section
noncomputable section

namespace NilBohr.WeightedInverse

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

theorem strict_upper_pow_vanishes {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    (k : ℕ) : ∀ i j, j.val < i.val + k → (N ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by intro heq; subst j; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hli : l.val < i.val + k
    · rw [ih i l hli, zero_mul]
    · have hjl : j ≤ l := by change j.val ≤ l.val; omega
      rw [hN l j hjl, mul_zero]

theorem strict_upper_pow_dimension_eq_zero {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0) :
    N ^ n = 0 := by
  ext i j
  exact strict_upper_pow_vanishes N hN n i j (by have := j.isLt; omega)

theorem upper_pow {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Upper A) (k : ℕ) : Upper (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (unitUpper_one (R := R) (n := n)).1
  | succ k ih =>
    rw [pow_succ]
    exact upper_mul _ _ ih hA

theorem degreeBound_pow (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) (hdA : DegreeBound a A)
    (k : ℕ) : DegreeBound a (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using degreeBound_one a
  | succ k ih =>
    rw [pow_succ]
    exact degreeBound_mul a ha _ _ (upper_pow A hA k) hA ih hdA

def inverseSeries {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, (1 - A) ^ k

theorem one_sub_strictUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    ∀ i j, j ≤ i → (1 - A) i j = 0 := by
  intro i j hji
  rcases lt_or_eq_of_le hji with hlt | rfl
  · simp [hA.1 i j hlt, ne_of_gt hlt]
  · simp [hA.2 j]

theorem inverseSeries_mul {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    inverseSeries A * A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := geom_sum_mul_neg (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem mul_inverseSeries {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    A * inverseSeries A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := mul_neg_geom_sum (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem inverseSeries_unitUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) : UnitUpper (inverseSeries A) := by
  have hN := one_sub_strictUpper A hA
  constructor
  · intro i j hji
    simp only [inverseSeries, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    exact strict_upper_pow_vanishes _ hN k i j (by change j.val < i.val at hji; omega)
  · intro i
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    simp only [inverseSeries, Matrix.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      exact strict_upper_pow_vanishes _ hN k i i (by omega)
    · simp [Finset.mem_range, hn]

theorem inverseSeries_degreeBound (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    DegreeBound a (inverseSeries A) := by
  have hN : Upper (1 - A) := fun i j hij => one_sub_strictUpper A hA i j hij.le
  have hdN : DegreeBound a (1 - A) := by
    intro i j
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degreeBound_one a i j) (hdA i j))
  intro i j
  simp only [inverseSeries, Matrix.sum_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact degreeBound_pow a ha (1 - A) hN hdN k i j

/-- Full inverse closure in Lemma 3.1, with both inverse identities. -/
theorem polynomial_inverse_closed (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ A * C = 1 ∧ C * A = 1 :=
  ⟨inverseSeries A, inverseSeries_unitUpper A hA, inverseSeries_degreeBound a ha A hA hdA,
    mul_inverseSeries A hA, inverseSeries_mul A hA⟩

/-- Extraction respects the two inverse identities as well as multiplication. -/
theorem extract_inverseSeries (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    extract a A * extract a (inverseSeries A) = 1 ∧
      extract a (inverseSeries A) * extract a A = 1 := by
  have hC := inverseSeries_unitUpper A hA
  have hdC := inverseSeries_degreeBound a ha A hA hdA
  have he : extract a (1 : Matrix (Fin n) (Fin n) ℝ[X]) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [extract]
    · simp [extract, hij]
  constructor
  · rw [← extract_mul a ha A _ hA.1 hC.1 hdA hdC, mul_inverseSeries A hA, he]
  · rw [← extract_mul a ha _ A hC.1 hA.1 hdC hdA, inverseSeries_mul A hA, he]

end NilBohr.WeightedInverse
