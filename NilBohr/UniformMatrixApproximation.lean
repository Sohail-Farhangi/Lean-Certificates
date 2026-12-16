module

public import NilBohr.BoundedStepRounding
public import NilBohr.LeadingCoefficientControl

/-!
# Uniform matrix approximation from an omitted shell color

The uniform parameters are chosen before the weights and polynomial
coefficients. The first theorem assembles bounded-step rounding, actual
lattice-size invariance, and the full real-interval coefficient estimate.
-/

@[expose] public section

noncomputable section

namespace NilBohr.UniformMatrixApproximation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- Every integer sample in the fixed rescaled interval maps back into the
original `k`-term interval, uniformly over the bounded start and step. -/
theorem bounded_affine_sample_lt (W k b q j : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hb : b < W) (hq : q < W)
    (hj : j ≤ Nat.floor (((k : ℝ) - 1) / (2 * W))) : b + q * j < k := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hbR : (b : ℝ) ≤ W := by exact_mod_cast hb.le
  have hqR : (q : ℝ) ≤ W := by exact_mod_cast hq.le
  have hJ : 0 ≤ ((k : ℝ) - 1) / (2 * W) :=
    div_nonneg (by linarith) (by positivity)
  have hjR : (j : ℝ) ≤ ((k : ℝ) - 1) / (2 * W) :=
    (show (j : ℝ) ≤ Nat.floor (((k : ℝ) - 1) / (2 * W)) by exact_mod_cast hj).trans
      (Nat.floor_le hJ)
  have hidentity : (W : ℝ) * (((k : ℝ) - 1) / (2 * W)) = ((k : ℝ) - 1) / 2 := by
    field_simp
  have hbound : (b : ℝ) + q * j ≤ (W : ℝ) + W * (((k : ℝ) - 1) / (2 * W)) :=
    add_le_add hbR (mul_le_mul hqR hjR (Nat.cast_nonneg j) hWR.le)
  rw [hidentity] at hbound
  have hfinal : (b : ℝ) + q * j < k := by linarith
  exact_mod_cast hfinal

/-- The uniform analytic and rounding conclusion underlying Proposition 3.7.
The shell width and bounded-step constant are independent of all polynomial
coefficients and of the weight pattern (apart from its common bound `D`).
No abstract size-function or compact-family hypotheses remain. -/
theorem uniform_rounded_coefficient_bound (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 2 * W + 1 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧
        ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
          UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
          IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
          ∀ i j, i < j →
            |extract a Q i j| ≤
              ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
                  ((a j - a i).factorial : ℝ)) * (3 / 4) /
                (((k : ℝ) - 1) / (2 * W)) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  refine ⟨h, hh, W, hW, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  refine ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, ?_⟩
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hindex := bounded_affine_sample_lt W k b q j hW hk hb hqW hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) hindex
  intro i j hij
  exact hcoeff Q hQ hQdeg J hJ hsamples c hc homitQ i j hij (a j - a i)
    (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)

/-- Conversion of the real-interval estimate into a `k⁻ʷ` estimate after
any nonnegative bounded dilation. The loss `4W` accounts for both the
bounded step and the `k-1` endpoint convention. -/
theorem dilated_decay_bound (W k z L w : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hz : z ≤ L) (x B : ℝ) (hB : 0 ≤ B)
    (hx : |x| ≤ B / (((k : ℝ) - 1) / (2 * W)) ^ w) :
    |(z : ℝ) ^ w * x| ≤ B * (4 * L * W) ^ w / (k : ℝ) ^ w := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ k := by
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
    linarith
  have hkpos : (0 : ℝ) < k := by linarith
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hidentity : (2 * (W : ℝ)) * J = (k : ℝ) - 1 := by
    dsimp [J]
    field_simp
  have hratio : (z : ℝ) / J ≤ (4 * L * W) / (k : ℝ) := by
    calc
      (z : ℝ) / J ≤ (L : ℝ) / J :=
        div_le_div_of_nonneg_right (by exact_mod_cast hz) hJ.le
      _ ≤ (4 * L * W) / (k : ℝ) := by
        apply (div_le_div_iff₀ hJ hkpos).mpr
        have htwice : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left htwice (Nat.cast_nonneg (α := ℝ) L)
        have hscaled := congrArg (fun y : ℝ => (2 * L) * y) hidentity
        nlinarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg z) w)]
  calc
    (z : ℝ) ^ w * |x| ≤ (z : ℝ) ^ w * (B / J ^ w) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Nat.cast_nonneg z) w)
    _ = B * ((z : ℝ) / J) ^ w := by
      conv_rhs => rw [div_pow]
      ring
    _ ≤ B * ((4 * L * W) / (k : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg z) hJ.le) hratio w) hB
    _ = B * (4 * L * W) ^ w / (k : ℝ) ^ w := by rw [div_pow]; ring

/-- A common factor clears all factorial denominators for every positive
step below `W`. The quotient factor is also bounded by the common factor. -/
theorem common_clearing_factor (D W q : ℕ) (hq : 0 < q) (hqW : q < W) :
    ∃ z : ℕ, D.factorial ∣ z ∧ z * q = D.factorial * W.factorial ∧
      z ≤ D.factorial * W.factorial := by
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hq hqW.le
  let z := D.factorial * t
  have hz : z * q = D.factorial * W.factorial := by
    rw [ht]
    dsimp [z]
    ring
  refine ⟨z, dvd_mul_right _ _, hz, ?_⟩
  calc
    z = z * 1 := by simp
    _ ≤ z * q := Nat.mul_le_mul_left z (by omega)
    _ = D.factorial * W.factorial := hz

/-- Proposition 3.7's uniform matrix coefficient conclusion, with one
natural dilation factor and one shell width chosen before the weight
pattern, polynomial coefficients, and interval length. The correction is
an actual integral unitriangular matrix. -/
theorem uniform_matrix_approximation (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℕ → ℝ, (∀ w, 0 < B w) ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, W, hW, huniform⟩ := uniform_rounded_coefficient_bound (n := n) D r hr
  let L := D.factorial * W.factorial
  let B : ℕ → ℝ := fun w =>
    (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
      (4 * L * W) ^ w + 1
  refine ⟨L, by dsimp [L]; positivity, h, hh, 2 * W + 1, by omega, B, ?_, ?_⟩
  · intro w
    dsimp [B]
    positivity
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, hcoeff⟩ :=
    huniform a ha hD A hA hdA k hk c hc homit
  obtain ⟨z, hzdiv, hzq, hzle⟩ := common_clearing_factor D W q hq hqW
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
    let w := a j - a i
    let B₀ : ℝ := ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hdecay := dilated_decay_bound W k z L w hW hk hzle (extract a Q i j)
      B₀ hB₀ (hcoeff i j hij)
    change |(z : ℝ) ^ w * extract a Q i j| ≤ B w / (k : ℝ) ^ w
    calc
      |(z : ℝ) ^ w * extract a Q i j| ≤ B₀ * (4 * L * W) ^ w / (k : ℝ) ^ w := hdecay
      _ ≤ B w / (k : ℝ) ^ w := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) w)
        dsimp [B, B₀]
        linarith

/-- A single positive constant can replace the weight-dependent constants
because all positive weights are bounded by the fixed parameter `D`. -/
theorem uniform_matrix_approximation_common_constant (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℝ, 0 < B ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation (n := n) D r hr
  let B' := 1 + ∑ w ∈ Finset.range (D + 1), B w
  have hsum : 0 ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.sum_nonneg (fun w hw => (hB w).le)
  refine ⟨L, hL, h, hh, k₀, hk₀, B', by dsimp [B']; linarith, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ := happrox a ha hD A hA hdA k hk c hc homit
  refine ⟨γ, E, hγ, hiγ, hE, heq, ?_⟩
  intro i j hij
  apply (hbound i j hij).trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) _)
  have hmem : a j - a i ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by have := hD i j hij; omega)
  have hle : B (a j - a i) ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.single_le_sum (fun w hw => (hB w).le) hmem
  dsimp [B']
  linarith

end NilBohr.UniformMatrixApproximation
