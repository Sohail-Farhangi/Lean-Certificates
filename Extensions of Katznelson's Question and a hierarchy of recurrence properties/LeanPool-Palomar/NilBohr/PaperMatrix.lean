module

public import NilBohr.CanonicalRepInvariance
public import NilBohr.LeadingCoefficientControl
public import NilBohr.ActualSizeColoring

/-! # Direct formulations of Lemmas 3.1, 3.2 and 3.5 -/

@[expose] public section
noncomputable section

namespace NilBohr.PaperMatrix
open Polynomial Matrix WeightedMatrices PolynomialRounding LeadingCoefficientControl
open CanonicalRepresentative MatrixPolynomialOscillation ActualSizeColoring SizeFunction

variable {n : ℕ}

/-- Dilation is a multiplicative bijection on the unitriangular group.
The two matrix identities also specify its inverse. -/
theorem dilation_automorphism (a : Fin n → ℕ) (ha : Monotone a)
    (u : ℝ) (hu : u ≠ 0) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper (dilate a u A)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper B →
       dilate a u (A * B) = dilate a u A * dilate a u B) ∧
    (∀ A, dilate a u⁻¹ (dilate a u A) = A) ∧
    ∀ A, dilate a u (dilate a u⁻¹ A) = A :=
  ⟨unitUpper_dilate a u, fun A B hA hB => dilate_mul a ha u A B hA.1 hB.1,
    dilate_inv a u hu, fun A => by rw [dilate_dilate, mul_inv_cancel₀ hu, dilate_one]⟩

def rep (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (t : ℝ) :=
  canonicalRep (evalMat A t) (fun _ _ => -(1 / 2 : ℝ)) (unitUpper_evalMat A hA t)

/-- Lemma 3.2 directly for the canonical representatives in one box. -/
theorem rounding_of_common_box (a : Fin n → ℕ) (ha : Monotone a) (D M : ℕ)
    (hD : ∀ i j, i < j → a j - a i ≤ D) (hM : D + 2 ≤ M)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A)
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (hbox : ∀ i j, i < j → ∀ t : ℕ, t < M →
      rep A hA t i j ∈ Set.Icc (lo i j) (lo i j + ξ)) :
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t : ℕ, t < M → evalMat Q t = rep A hA t) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) := by
  let B (t : ℝ) := chosenCorrection (evalMat A t) (fun _ _ => -(1 / 2 : ℝ))
    (unitUpper_evalMat A hA t)
  have spec (t : ℝ) : UnitUpper (B t) ∧ IntegralMatrix (B t) := by
    have h := chosenCorrection_spec (evalMat A t) (fun _ _ => -(1 / 2 : ℝ))
      (unitUpper_evalMat A hA t)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨C,Q,hC,hQ,hdC,hdQ,hi,hp,_,hr,hf⟩ := polynomial_rounding a ha A hA hdA M
    B (rep A hA) (fun t _ => (spec t).1) (fun t _ => (spec t).2) (fun _ _ => rfl)
    lo ξ (by intro i j hij; have := hD i j hij; omega) hbox
    (fun i j hij => lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (hD i j hij))) hξ) hsmall)
  exact ⟨C,Q,hC,hQ,hdC,hdQ,hi,hp,hr,hf⟩

/-- Lemma 3.5 with the actual size function on the normalized family. -/
theorem size_uniform_sampling (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ b ∈ normalizedPolynomialCurves (ι := OffDiagonal n) D ρ,
        ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
          ∃ j : ℕ, j ≤ Nat.floor T ∧
            Int.floor (size (coordinateMatrix (coefficientCurve D b ((j : ℝ) / T))) / h)
              % (r : ℤ) = c :=
  normalized_family_uniform_sampling D ρ _ continuous_coordinateSize
    (normalized_coordinateSize_varies D ρ hρ) r hr

end NilBohr.PaperMatrix
