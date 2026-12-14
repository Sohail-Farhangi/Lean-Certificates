module

public import NilBohr.BoxProgression
public import NilBohr.ActualSizeColoring
public import NilBohr.CanonicalRepresentative

/-!
# Bounded-step polynomial rounding

The auxiliary box coloring is applied to centered canonical representatives,
then the polynomial-rounding lemma lifts the finite integer corrections to
one integer-valued polynomial matrix. All bounds are chosen before the
coefficients of the original polynomial matrix.
-/

@[expose] public section

noncomputable section

namespace NilBohr.BoundedStepRounding

open Polynomial Matrix WeightedMatrices PolynomialRounding
open CanonicalRepresentative MatrixPolynomialOscillation ActualSizeColoring
open BoxProgression SizeFunction
open scoped BigOperators

variable {n : ℕ}

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

theorem evalMat_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q t : ℝ) :
    evalMat (affine A b q) t = evalMat A (b + q * t) := by
  ext i j
  simp only [evalMat, affine, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [add_comm]

/-- Uniform bounded-step extraction and polynomial rounding. The resulting
lift is initially canonical-size; the correction is integer-valued on all
integers, allowing lattice-size invariance on the entire later interval. -/
theorem bounded_step_polynomial_rounding (D M : ℕ) (hM : D + 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, Monotone a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
        ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
          ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
            UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
            IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
            (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) ∧
            (∀ z : ℤ, size (evalMat Q z) = size (evalMat A ((b : ℝ) + q * z))) ∧
            ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
              (C i j).coeff (a j - a i)) := by
  classical
  let P : ℕ := 2 ^ (D + 2)
  have hP : 0 < P := by positivity
  obtain ⟨W, hW, hextract⟩ := finite_box_progression (OffDiagonal n) P M hP (by omega)
  refine ⟨W, hW, ?_⟩
  intro a ha hD A hA hdA
  have hrepresentatives : ∀ t : ℝ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
        InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (evalMat A t * C) := by
    intro t
    exact correction_exists _ _ (unitUpper_evalMat A hA t)
  choose Γ hΓunit hΓint hΓbox using hrepresentatives
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => evalMat A t * Γ t
  have hR : ∀ t : ℝ, ∀ i j, i < j → |R t i j| ≤ 1 / 2 := by
    intro t i j hij
    have hb := hΓbox t i j hij
    change -(1 / 2 : ℝ) ≤ R t i j ∧ R t i j < -(1 / 2 : ℝ) + 1 at hb
    exact abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  obtain ⟨b, q, hb, hq, hqW, hend, lo, hbox⟩ :=
    hextract (fun k => matrixCoordinates (R k))
      (fun k ij => hR k ij.val.1 ij.val.2 ij.property)
  let A' := affine A (b : ℝ) (q : ℝ)
  let Γ' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Γ ((b : ℝ) + q * t)
  let R' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => R ((b : ℝ) + q * t)
  let lower : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if hij : i < j then lo ⟨(i, j), hij⟩ else 0
  have hprod : ∀ k < M, evalMat A' (k : ℝ) * Γ' (k : ℝ) = R' (k : ℝ) := by
    intro k hk
    dsimp [A', Γ', R', R]
    rw [evalMat_affine]
  have hsmall : ∀ i j, i < j →
      (2 : ℝ) ^ (a j - a i + 1) * (1 / (P : ℝ)) < 1 := by
    intro i j hij
    rw [mul_one_div, div_lt_one (by exact_mod_cast hP)]
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by have := hD i j hij; omega)
  have hbox' : ∀ i j, i < j → ∀ k < M,
      R' (k : ℝ) i j ∈ Set.Icc (lower i j) (lower i j + 1 / (P : ℝ)) := by
    intro i j hij k hk
    have hb := hbox k hk (⟨(i, j), hij⟩ : OffDiagonal n)
    simpa only [R', lower, dite_eq_left hij, matrixCoordinates,
      Nat.cast_add, Nat.cast_mul, mul_comm (q : ℝ) (k : ℝ)] using hb
  obtain ⟨C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, hmC, hmQ, hfac⟩ :=
    polynomial_rounding a ha A' (unitUpper_affine A hA _ _)
      (degreeBound_affine a A hdA _ _) M Γ' R'
      (fun k hk => hΓunit _) (fun k hk => hΓint _) hprod lower (1 / (P : ℝ))
      (by intro i j hij; have := hD i j hij; omega) hbox' hsmall
  refine ⟨b, q, hb, hq, hqW, hend, C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, ?_, ?_, hfac⟩
  · intro k hk i j hij
    rw [hmQ k hk]
    exact hR _ i j hij
  · intro z
    rw [← hCQ, evalMat_mul]
    let hlat : Lattice n := ⟨evalMat C z, unitUpper_evalMat C hC z, hiC z⟩
    rw [show evalMat C (z : ℝ) = hlat.val from rfl, size_mul_lattice]
    dsimp only [A']
    rw [evalMat_affine]

end NilBohr.BoundedStepRounding
