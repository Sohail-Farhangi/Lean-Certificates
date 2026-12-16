module

public import NilBohr.UniformMatrixApproximation
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The displayed weight-dependent estimate of Proposition 3.7

Using the entire integer interval after bounded-step extraction retains the
factor `2 L` in the coefficient bound. The common clearing factor can be
chosen as `D! * W!`; no minimality of that factor is needed.
-/

@[expose] public section
noncomputable section

namespace NilBohr.SharpMatrixApproximation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction UniformMatrixApproximation

variable {n : ℕ}

/-- The natural-number endpoint is the real floor used in the paper. -/
theorem full_interval_eq_floor (k b q : ℕ) (hb : b + 1 ≤ k) :
    (k - 1 - b) / q = Nat.floor (((k : ℝ) - 1 - b) / q) := by
  have hk : 1 ≤ k := by omega
  have hb' : b ≤ k - 1 := by omega
  have hcast : ((k - 1 - b : ℕ) : ℝ) = (k : ℝ) - 1 - b := by
    rw [Nat.cast_sub hb', Nat.cast_sub hk, Nat.cast_one]
  rw [← hcast, Nat.floor_div_eq_div]

/-- The maximal integer rescaled interval remains inside the original
progression and loses at most half its length after multiplication by its step. -/
theorem full_interval_bounds (W k b q : ℕ) (hk : 4 * W + 2 ≤ k)
    (hb : b < W) (hq : 0 < q) (hqW : q < W) :
    let J := (k - 1 - b) / q
    0 < J ∧ k ≤ 2 * (q * J) ∧ ∀ j : ℕ, j ≤ J → b + q * j < k := by
  dsimp
  have hsub : k - 1 - b + b + 1 = k := by omega
  have hrem := Nat.mod_lt (k - 1 - b) hq
  have hdivision := Nat.mod_add_div (k - 1 - b) q
  have hlength : k ≤ 2 * (q * ((k - 1 - b) / q)) := by omega
  have hpos : 0 < (k - 1 - b) / q := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, Nat.mul_zero] at hlength
    omega
  refine ⟨hpos, hlength, ?_⟩
  intro j hj
  have hmul := Nat.mul_le_mul_left q hj
  omega

/-- The endpoint and step inequalities give exactly the ratio `2L/k`. -/
theorem sharp_dilated_decay (k J q z L w : ℕ) (hk : 0 < k) (hJ : 0 < J)
    (hlength : k ≤ 2 * (q * J)) (hzq : z * q = L)
    (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B / (J : ℝ) ^ w) :
    |(z : ℝ) ^ w * x| ≤ B * (2 * L) ^ w / (k : ℝ) ^ w := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlengthR : (k : ℝ) ≤ 2 * ((q : ℝ) * J) := by exact_mod_cast hlength
  have hzqR : (z : ℝ) * q = L := by exact_mod_cast hzq
  have hratio : (z : ℝ) / J ≤ (2 * L) / (k : ℝ) := by
    apply (div_le_div_iff₀ hJR hkR).mpr
    have hmul := mul_le_mul_of_nonneg_left hlengthR (Nat.cast_nonneg (α := ℝ) z)
    calc
      (z : ℝ) * k ≤ z * (2 * ((q : ℝ) * J)) := hmul
      _ = 2 * (z * q) * J := by ring
      _ = (2 * L) * J := by rw [hzqR]
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg z) w)]
  calc
    (z : ℝ) ^ w * |x| ≤ (z : ℝ) ^ w * (B / (J : ℝ) ^ w) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Nat.cast_nonneg z) w)
    _ = B * ((z : ℝ) / J) ^ w := by rw [div_pow]; ring
    _ ≤ B * ((2 * L) / (k : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg z) hJR.le) hratio w) hB
    _ = B * (2 * L) ^ w / (k : ℝ) ^ w := by rw [div_pow]; ring

/-- Proposition 3.7 with the explicit bound `(3/4) b_w (2L)^w/k^w`.
The parameters `L`, shell width, and threshold are chosen before the weight
pattern and every polynomial coefficient. The matrix correction is integral
and unitriangular. -/
theorem sharp_uniform_matrix_approximation (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * L) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  let L := D.factorial * W.factorial
  refine ⟨L, by dsimp [L]; positivity, h, hh, 4 * W + 2, by omega, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  let J := (k - 1 - b) / q
  obtain ⟨hJ, hlength, hindex⟩ := full_interval_bounds W k b q hk hb hq hqW
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor (J : ℝ) →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) (hindex j hjJ)
  have hbound : ∀ i j, i < j → |extract a Q i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4) / (J : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact hcoeff Q hQ hQdeg J hJR hsamples c hc homitQ i j hij (a j - a i)
      (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)
  obtain ⟨z, hzdiv, hzq, _⟩ := common_clearing_factor D W q hq hqW
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ i j, a j - a i ≤ D := by
    intro i j
    by_cases hij : i < j
    · exact hD i j hij
    · have hji := ha.monotone (le_of_not_gt hij)
      omega
  let γ := dilate a (z : ℝ) (extract a C)
  let E := dilate a (z : ℝ) (extract a Q)
  refine ⟨γ, E,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a C hC),
    LeadingCoefficientControl.dilate_extract_integral a C hdC hiC D z hDall hzdiv,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a Q hQ), ?_, ?_⟩
  · have heq := LeadingCoefficientControl.extracted_factorization a ha.monotone
      A C Q hA.1 hC.1 hdA hdC (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) hprod
    simpa only [hzqR] using heq
  · intro i j hij
    exact sharp_dilated_decay k J q z L (a j - a i) (by omega) hJ hlength hzq
      (extract a Q i j)
      (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4)) (by positivity) (hbound i j hij)

end NilBohr.SharpMatrixApproximation
