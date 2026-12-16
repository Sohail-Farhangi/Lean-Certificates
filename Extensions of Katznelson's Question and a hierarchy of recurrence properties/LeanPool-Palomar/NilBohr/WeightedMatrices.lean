module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic

/-!
# Weighted coefficient extraction for upper triangular polynomial matrices

The cumulative weights `a` encode the paper's weights by `w(i,j)=a(j)-a(i)`.
The main identity is the multiplicativity assertion in Lemma 3.1. No
commutative approximation of matrix multiplication is made.
-/

@[expose] public section

noncomputable section

namespace NilBohr.WeightedMatrices

open Polynomial Matrix
open scoped BigOperators

variable {n : ℕ}

def Upper {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j < i → A i j = 0

def DegreeBound (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ i j, (A i j).natDegree ≤ a j - a i

def extract (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j).coeff (a j - a i)

def dilate (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u ^ (a j - a i) * A i j

theorem weight_add (a : Fin n → ℕ) (ha : Monotone a)
    {i k j : Fin n} (hik : i ≤ k) (hkj : k ≤ j) :
    (a k - a i) + (a j - a k) = a j - a i := by
  have h₁ := ha hik
  have h₂ := ha hkj
  omega

theorem upper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : Upper A) (hB : Upper B) :
    Upper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (le_of_not_gt hki)
    rw [hB k j hjk, mul_zero]

theorem degreeBound_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    DegreeBound a (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · calc
        (A i k * B k j).natDegree ≤ (A i k).natDegree + (B k j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (a k - a i) + (a j - a k) := Nat.add_le_add (hdA i k) (hdB k j)
        _ = a j - a i := weight_add a ha hik hkj
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

/-- Weighted leading coefficient extraction is multiplicative, including all
noncommutative cross terms of the matrix product (Lemma 3.1). -/
theorem extract_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    extract a (A * B) = extract a A * extract a B := by
  ext i j
  simp only [extract, Matrix.mul_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (hdA i k) (hdB k j)
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_mul (a : Fin n → ℕ) (ha : Monotone a) (u : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hB : Upper B) :
    dilate a u (A * B) = dilate a u A * dilate a u B := by
  ext i j
  simp only [dilate, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj, pow_add]
      ring
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_dilate (a : Fin n → ℕ) (u v : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u (dilate a v A) = dilate a (u * v) A := by
  ext i j
  simp [dilate, mul_pow, mul_assoc]

@[simp] theorem dilate_one (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a 1 A = A := by
  ext i j
  simp [dilate]

theorem dilate_inv (a : Fin n → ℕ) (u : ℝ) (hu : u ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u⁻¹ (dilate a u A) = A := by
  rw [dilate_dilate, inv_mul_cancel₀ hu, dilate_one]

/-- Affine substitution scales the coefficient of a prescribed upper degree
bound by the corresponding power of the slope, including when the true degree
is smaller. This is equation (3.5)'s scalar identity. -/
theorem coeff_comp_affine (p : ℝ[X]) (w : ℕ) (hp : p.natDegree ≤ w)
    (b q : ℝ) (hq : q ≠ 0) :
    (p.comp (C q * X + C b)).coeff w = q ^ w * p.coeff w := by
  have hlin : (C q * X + C b).natDegree = 1 := Polynomial.natDegree_linear hq
  rcases lt_or_eq_of_le hp with hlt | heq
  · have hcomp : (p.comp (C q * X + C b)).natDegree < w := by
      calc
        (p.comp (C q * X + C b)).natDegree ≤ p.natDegree *
            (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
        _ = p.natDegree := by rw [hlin, mul_one]
        _ < w := hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcomp,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · have h := p.coeff_comp_degree_mul_degree (by rw [hlin]; decide)
    rw [hlin, mul_one, Polynomial.leadingCoeff_linear hq] at h
    rw [← heq, Polynomial.coeff_natDegree]
    exact h.trans (mul_comm _ _)

def affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => (A i j).comp (C q * X + C b)

theorem upper_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A)
    (b q : ℝ) : Upper (affine A b q) := by
  intro i j hji
  simp [affine, hA i j hji]

theorem degreeBound_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) : DegreeBound a (affine A b q) := by
  intro i j
  calc
    ((A i j).comp (C q * X + C b)).natDegree ≤
        (A i j).natDegree * (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
    _ ≤ (A i j).natDegree * 1 :=
      Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
    _ ≤ a j - a i := by simpa using hA i j

/-- The second identity in (3.5). -/
theorem extract_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) (hq : q ≠ 0) :
    extract a (affine A b q) = dilate a q (extract a A) := by
  ext i j
  exact coeff_comp_affine (A i j) (a j - a i) (hA i j) b q hq

/-- Constant unitriangular matrices extract to the identity when off-diagonal
weights are strictly positive, as asserted in Lemma 3.1. -/
theorem extract_constant (a : Fin n → ℕ) (ha : StrictMono a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hdiag : ∀ i, A i i = 1) :
    extract a (fun i j => C (A i j)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [extract, hdiag]
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hw : a j - a i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (ha hij'))
      simp [extract, Polynomial.coeff_C, hw, hij]
    · simp [extract, hA i j hji, hij]

end NilBohr.WeightedMatrices
