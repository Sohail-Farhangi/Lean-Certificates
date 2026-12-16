module

public import NilBohr.UniformMatrixApproximation
public import NilBohr.Definitions

/-!
# A finite coloring for matrix polynomial orbits

Predilation removes the fixed denominator-clearing factor from Proposition
3.7. The resulting finite coloring controls the weighted leading matrix at
the common difference of every omitted-color arithmetic progression.
-/

@[expose] public section

noncomputable section

namespace NilBohr.MatrixOrbitColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open SizeFunction BoundedStepRounding UniformMatrixApproximation

variable {n : ℕ}

/-- The shell residue is an actual element of the finite color set. -/
def shellColor (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Fin r :=
  ⟨(Int.floor (size A / h) % (r : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero hr.ne').mpr
      (Int.emod_lt_of_pos _ (by exact_mod_cast hr))⟩

theorem shellColor_cast_val (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((shellColor r hr h A).val : ℤ) = Int.floor (size A / h) % (r : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne'))

theorem shellColor_ne_iff (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin r) :
    shellColor r hr h A ≠ c ↔ Int.floor (size A / h) % (r : ℤ) ≠ (c.val : ℤ) := by
  constructor
  · intro hne heq
    apply hne
    apply Fin.ext
    have hh := (shellColor_cast_val r hr h A).trans heq
    exact_mod_cast hh
  · intro hne heq
    apply hne
    rw [← shellColor_cast_val r hr h A, heq]

/-- The shell coloring is unchanged by any right integral unitriangular
correction, which is exactly the well-definedness needed on right cosets. -/
theorem shellColor_mul_lattice (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    shellColor r hr h (A * C.val) = shellColor r hr h A := by
  apply Fin.ext
  simp only [shellColor, size_mul_lattice]

/-- Weighted dilation of a polynomial matrix, with the scalar represented
as a constant polynomial in every entry. -/
def dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => Polynomial.C (u ^ (a j - a i)) * A i j

theorem unitUpper_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (dilatePolynomial a u A) := by
  constructor
  · intro i j hji
    simp [dilatePolynomial, hA.1 i j hji]
  · intro i
    simp [dilatePolynomial, hA.2 i]

theorem degreeBound_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : DegreeBound a A) :
    DegreeBound a (dilatePolynomial a u A) := by
  intro i j
  calc
    (Polynomial.C (u ^ (a j - a i)) * A i j).natDegree ≤
        (Polynomial.C (u ^ (a j - a i))).natDegree + (A i j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ a j - a i := by simpa only [Polynomial.natDegree_C, zero_add] using hA i j

theorem extract_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    extract a (dilatePolynomial a u A) = dilate a u (extract a A) := by
  ext i j
  simp only [extract, dilatePolynomial, dilate, Polynomial.coeff_C_mul]

theorem evalMat_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (dilatePolynomial a u A) t = dilate a u (evalMat A t) := by
  ext i j
  simp [evalMat, dilatePolynomial, dilate]

/-- Arithmetic-progression form of the uniform matrix coloring theorem.
The final leading matrix is dilated only by the common difference `d`;
the fixed denominator-clearing factor has been absorbed into the coloring.
All constants precede the weights and polynomial coefficients. -/
theorem matrix_polynomial_orbit_coloring (D r : ℕ) (hr : 1 ≤ r) :
    ∃ B > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∃ coloring : ℕ → Fin r,
      ∀ α d k : ℕ, 0 < d → k₀ ≤ k → OmitsColor coloring α d k →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (d : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation_common_constant (n := n) D r hr
  refine ⟨B, hB, k₀, hk₀, ?_⟩
  intro a ha hD A hA hdA
  have hrpos : 0 < r := by omega
  let A' := dilatePolynomial a (L : ℝ)⁻¹ A
  have hA' : UnitUpper A' := unitUpper_dilatePolynomial a _ A hA
  have hdA' : DegreeBound a A' := degreeBound_dilatePolynomial a _ A hdA
  let coloring : ℕ → Fin r := fun t => shellColor r hrpos h (evalMat A' (t : ℝ))
  refine ⟨coloring, ?_⟩
  intro α d k hd hk homit
  obtain ⟨c, hc⟩ := homit
  let P := affine A' (α : ℝ) (d : ℝ)
  have hP : UnitUpper P := unitUpper_affine A' hA' _ _
  have hdP : DegreeBound a P := degreeBound_affine a A' hdA' _ _
  have hresidue : ∀ j : ℕ, j < k →
      Int.floor (size (evalMat P j) / h) % (r : ℤ) ≠ (c.val : ℤ) := by
    intro j hj
    have hne := (shellColor_ne_iff r hrpos h (evalMat A' ((α + j * d : ℕ) : ℝ)) c).mp (hc j hj)
    simpa only [P, evalMat_affine, Nat.cast_add, Nat.cast_mul,
      mul_comm (d : ℝ) (j : ℝ)] using hne
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ :=
    happrox a ha hD P hP hdP k hk c.val c.isLt hresidue
  refine ⟨γ, E, hγ, hiγ, hE, ?_, hbound⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hscale : (L : ℝ) * (d : ℝ) * (L : ℝ)⁻¹ = d := by field_simp
  have hextract : dilate a (L : ℝ) (extract a P) = dilate a (d : ℝ) (extract a A) := by
    dsimp only [P]
    rw [extract_affine a A' hdA' _ _ hdR]
    dsimp only [A']
    rw [extract_dilatePolynomial, dilate_dilate, dilate_dilate, hscale]
  rwa [hextract] at heq

end NilBohr.MatrixOrbitColoring
