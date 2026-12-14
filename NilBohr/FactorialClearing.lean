module

public import NilBohr.PolynomialRounding

/-!
# Clearing the denominators of weighted leading coefficients

The correction polynomial need not have integer coefficients. Integer-valued
polynomials only give factorial-integral coefficients. This file verifies
the common-factorial and weighted-dilation step explicitly.
-/

@[expose] public section

noncomputable section

namespace NilBohr.FactorialClearing

open Polynomial Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

theorem factorial_mul_integral_of_le (w D : ℕ) (hwD : w ≤ D) (x : ℝ)
    (hx : IsIntegralReal ((w.factorial : ℝ) * x)) :
    IsIntegralReal ((D.factorial : ℝ) * x) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hwD
  have heq : (D.factorial : ℝ) * x = (k : ℝ) * ((w.factorial : ℝ) * x) := by
    rw [hk, Nat.cast_mul]
    ring
  rw [heq]
  simpa only [Int.cast_natCast] using (IsIntegralReal.intCast (k : ℤ)).mul hx

theorem nat_pow_mul_integral (k w : ℕ) (x : ℝ)
    (hx : IsIntegralReal x) : IsIntegralReal ((k : ℝ) ^ w * x) := by
  simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using
    (IsIntegralReal.intCast ((k ^ w : ℕ) : ℤ)).mul hx

theorem factorial_pow_mul_integral (w D : ℕ) (hwD : w ≤ D) (x : ℝ)
    (hx : IsIntegralReal ((w.factorial : ℝ) * x)) :
    IsIntegralReal ((D.factorial : ℝ) ^ w * x) := by
  cases w with
  | zero => simpa using hx
  | succ w =>
    have hclear := factorial_mul_integral_of_le (w + 1) D hwD x hx
    have hpow := nat_pow_mul_integral D.factorial w
      ((D.factorial : ℝ) * x) hclear
    simpa only [pow_succ, mul_assoc] using hpow

theorem unitUpper_extract (a : Fin n → ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X]) (hC : UnitUpper C) :
    UnitUpper (extract a C) := by
  constructor
  · intro i j hji
    simp [extract, hC.1 i j hji]
  · intro i
    simp [extract, hC.2 i]

theorem unitUpper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (dilate a u A) := by
  constructor
  · intro i j hji
    simp [dilate, hA.1 i j hji]
  · intro i
    simp [dilate, hA.2 i]

/-- Multiplying weights by the common factorial produces an actual integral
unitriangular matrix, even though the original correction polynomial can
have nonintegral monomial coefficients. -/
theorem cleared_extract_integral (a : Fin n → ℕ) (D : ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X])
    (hC : UnitUpper C) (hdC : DegreeBound a C) (hiC : IntegerValued C)
    (hD : ∀ i j, a j - a i ≤ D) :
    UnitUpper (dilate a (D.factorial : ℝ) (extract a C)) ∧
      IntegralMatrix (dilate a (D.factorial : ℝ) (extract a C)) := by
  refine ⟨unitUpper_dilate a _ _ (unitUpper_extract a C hC), ?_⟩
  intro i j
  apply factorial_pow_mul_integral (a j - a i) D (hD i j)
  apply factorial_mul_coeff_integral (C i j) (a j - a i) (hdC i j)
  intro k hk
  simpa only [evalMat, Int.cast_natCast] using hiC (k : ℤ) i j

/-- A single degree bound and small-box bound imply all of the entrywise
smallness inequalities used by the matrix rounding theorem. -/
theorem common_smallness (a : Fin n → ℕ) (D : ℕ) (ξ : ℝ)
    (hξ : 0 ≤ ξ) (hD : ∀ i j, a j - a i ≤ D)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1) :
    ∀ i j, (2 : ℝ) ^ (a j - a i + 1) * ξ < 1 := by
  intro i j
  apply lt_of_le_of_lt _ hsmall
  apply mul_le_mul_of_nonneg_right _ hξ
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hD i j) 1)

end NilBohr.FactorialClearing
