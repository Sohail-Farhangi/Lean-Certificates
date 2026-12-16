module

public import NilBohr.PolynomialRounding
public import NilBohr.Interpolation

/-!
# Denominator clearing and leading-coefficient control

The algebraic and coefficient-estimate part of Proposition 3.7. The polynomial
rounding factorization and the real-interval bound are explicit hypotheses;
the shell-coloring and first-exit arguments producing them are not assumed
silently. Factorial divisibility gives an actual integral matrix, not merely
an integer-valued polynomial whose monomial coefficients might be rational.
-/

@[expose] public section

noncomputable section

namespace NilBohr.LeadingCoefficientControl

open Polynomial Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

theorem upper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) : Upper (extract a A) := by
  intro i j hji
  simp [extract, hA i j hji]

theorem upper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) : Upper (dilate a u A) := by
  intro i j hji
  simp [dilate, hA i j hji]

theorem unitUpper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (extract a A) := by
  refine ⟨upper_extract a A hA.1, ?_⟩
  intro i
  simp [extract, hA.2 i]

theorem unitUpper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (dilate a u A) := by
  refine ⟨upper_dilate a u A hA.1, ?_⟩
  intro i
  simp [dilate, hA.2 i]

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

/-- Clearing denominators of an integer-valued polynomial's prescribed
top-degree coefficient. The degree-zero case is included. -/
theorem scaled_coeff_integral (p : Polynomial ℝ) (w D z : ℕ)
    (hdeg : p.natDegree ≤ w) (hwD : w ≤ D) (hz : D.factorial ∣ z)
    (hp : ∀ i ≤ w, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((z : ℝ) ^ w * p.coeff w) := by
  have hc := factorial_mul_coeff_integral p w hdeg hp
  by_cases hw : w = 0
  · simpa [hw] using hc
  · have hfac : w.factorial ∣ z :=
      (Nat.factorial_dvd_factorial hwD).trans hz
    have hpower : w.factorial ∣ z ^ w :=
      hfac.trans (dvd_pow_self z hw)
    obtain ⟨u, hu⟩ := hpower
    have hreal : (z : ℝ) ^ w = (w.factorial : ℝ) * (u : ℝ) := by
      exact_mod_cast hu
    have hi := (IsIntegralReal.intCast (u : ℤ)).mul hc
    simp only [Int.cast_natCast] at hi
    convert hi using 1
    rw [hreal]
    ring

/-- The matrix `δ_z τ(C)` is integral once `D!` divides `z`. -/
theorem dilate_extract_integral (a : Fin n → ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X]) (hdeg : DegreeBound a C)
    (hC : IntegerValued C) (D z : ℕ)
    (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z) :
    IntegralMatrix (dilate a (z : ℝ) (extract a C)) := by
  intro i j
  apply scaled_coeff_integral (C i j) (a j - a i) D z (hdeg i j) (hweights i j) hz
  intro k hk
  simpa only [evalMat, Int.cast_natCast] using hC (k : ℤ) i j

/-- Exact equation (3.30) followed by dilation: no noncommutative cross
term is discarded. The slope and the clearing factor combine to `z*q`. -/
theorem extracted_factorization (a : Fin n → ℕ) (ha : Monotone a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : Upper p) (hC : Upper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C)
    (b q z : ℝ) (hq : q ≠ 0) (hfactor : affine p b q * C = Q) :
    dilate a (z * q) (extract a p) * dilate a z (extract a C) =
      dilate a z (extract a Q) := by
  have he := congrArg (extract a) hfactor
  rw [extract_mul a ha (affine p b q) C (upper_affine p hp b q) hC
    (degreeBound_affine a p hdegp b q) hdegC,
    extract_affine a p hdegp b q hq] at he
  have hd := congrArg (dilate a z) he
  rw [dilate_mul a ha z _ _
    (upper_dilate a q _ (upper_extract a p hp)) (upper_extract a C hC),
    dilate_dilate] at hd
  exact hd

/-- The explicit weight-dependent coordinate bound after coefficient
extraction and dilation. This is the estimate preceding (3.25). -/
theorem dilated_coeff_bound (a : Fin n → ℕ) (ha : StrictMono a)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hdegQ : DegreeBound a Q)
    (J B z : ℝ) (hJ : 0 < J) (hz : 0 ≤ z)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B)
    (i j : Fin n) (hij : i < j) :
    |dilate a z (extract a Q) i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * B * (z / J) ^ (a j - a i) := by
  let w := a j - a i
  have hw : 0 < w := Nat.sub_pos_of_lt (ha hij)
  have hc := abs_coeff_le_of_bounded_interval (Q i j) w (hdegQ i j) hw
    J B hJ (hbound i j hij)
  change |z ^ w * (Q i j).coeff w| ≤ _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hz w)]
  calc
    z ^ w * |(Q i j).coeff w| ≤ z ^ w *
        (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w) :=
      mul_le_mul_of_nonneg_left hc (pow_nonneg hz w)
    _ = _ := by rw [div_pow]; ring

/-- The final algebraic portion of Proposition 3.7, conditional on precisely
the factorization and real-interval confinement obtained earlier in its proof. -/
theorem leading_coefficient_control (a : Fin n → ℕ) (ha : StrictMono a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : UnitUpper p) (hC : UnitUpper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C) (hint : IntegerValued C)
    (D z : ℕ) (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z)
    (b q J B : ℝ) (hq : q ≠ 0) (hJ : 0 < J)
    (hfactor : affine p b q * C = Q)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B) :
    ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
      dilate a ((z : ℝ) * q) (extract a p) * γ = E ∧
      ∀ i j, i < j → |E i j| ≤
        ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
          ((a j - a i).factorial : ℝ)) * B * ((z : ℝ) / J) ^ (a j - a i) := by
  have hQ : UnitUpper Q := by
    rw [← hfactor]
    exact unitUpper_mul _ _ (unitUpper_affine p hp b q) hC
  have hdegQ : DegreeBound a Q := by
    rw [← hfactor]
    exact degreeBound_mul a ha.monotone _ _ (upper_affine p hp.1 b q) hC.1
      (degreeBound_affine a p hdegp b q) hdegC
  refine ⟨dilate a (z : ℝ) (extract a C), dilate a (z : ℝ) (extract a Q),
    unitUpper_dilate a _ _ (unitUpper_extract a C hC),
    dilate_extract_integral a C hdegC hint D z hweights hz,
    unitUpper_dilate a _ _ (unitUpper_extract a Q hQ), ?_, ?_⟩
  · exact extracted_factorization a ha.monotone p C Q hp.1 hC.1
      hdegp hdegC b q (z : ℝ) hq hfactor
  · exact dilated_coeff_bound a ha Q hdegQ J B (z : ℝ) hJ (Nat.cast_nonneg z) hbound

end NilBohr.LeadingCoefficientControl
