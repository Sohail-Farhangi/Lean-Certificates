module

public import NilBohr.SharpMatrixApproximation
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Proposition 3.7 with the parameters in (3.23) and (3.25) -/

@[expose] public section
noncomputable section

namespace NilBohr.PaperDilation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction SharpMatrixApproximation

variable {n : ℕ}

/-- The dilation in (3.23). -/
def dilation (D W : ℕ) : ℕ :=
  D.factorial * (Finset.Icc 1 W).lcm id

theorem dilation_pos (D W : ℕ) : 0 < dilation D W := by
  refine Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero ?_)
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

theorem clears (D W q : ℕ) (hq : 0 < q) (hqW : q ≤ W) :
    ∃ z : ℕ, D.factorial ∣ z ∧ z * q = dilation D W := by
  have hd : q ∣ (Finset.Icc 1 W).lcm id :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hq, hqW⟩)
  obtain ⟨t, ht⟩ := hd
  refine ⟨D.factorial * t, dvd_mul_right _ _, ?_⟩
  rw [dilation, ht, Nat.mul_assoc, Nat.mul_comm t q]

/-- For arbitrary fixed dimension the threshold is exactly 4W + 2.
Both W and the shell width are independent of the coefficients. -/
theorem proposition_3_7 (D r : ℕ) (hr : 1 ≤ r) :
    ∃ W : ℕ, 0 < W ∧ ∃ h > (0 : ℝ),
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (dilation D W : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  let L := dilation D W
  refine ⟨W, hW, h, hh, ?_⟩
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
  obtain ⟨z, hzdiv, hzq⟩ := clears D W q hq hqW.le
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

end NilBohr.PaperDilation
