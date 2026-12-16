module

public import NilBohr.SizeFunction
public import NilBohr.MatrixPolynomialOscillation
public import NilBohr.NormalizedColoring

/-!
# The actual lattice-size shell coloring

This file instantiates the abstract analytic confinement mechanism with the
actual lattice-minimum size function, with no remaining continuity or
oscillation hypotheses. It also changes between polynomial matrices and
their finite coefficient arrays.
-/

@[expose] public section

noncomputable section

namespace NilBohr.ActualSizeColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open MatrixPolynomialOscillation SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- The actual size function in strictly-upper coordinates. -/
def coordinateSize (x : OffDiagonal n → ℝ) : ℝ := size (coordinateMatrix x)

theorem continuous_coordinateSize : Continuous (coordinateSize (n := n)) :=
  continuous_size_comp coordinateMatrix continuous_coordinateMatrix unitUpper_coordinateMatrix

/-- Lemma 3.4 for every normalized polynomial curve. Finite lattice
candidates are obtained from compactness of the actual curve image. -/
theorem normalized_coordinateSize_varies (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      coordinateSize (coefficientCurve D a u) ≠ coordinateSize (coefficientCurve D a v) := by
  classical
  let curve : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => coordinateMatrix (coefficientCurve D a t)
  let K := curve '' Set.Icc (0 : ℝ) 1
  have hcurve : Continuous curve :=
    continuous_coordinateMatrix.comp (continuous_coefficientCurve_time D a)
  have hK : IsCompact K := isCompact_Icc.image hcurve
  have hunit : ∀ A ∈ K, UnitUpper A := by
    rintro _ ⟨t, ht, rfl⟩
    exact unitUpper_coordinateMatrix _
  obtain ⟨S, hS⟩ := finite_selection_on_compact K hK hunit
  let T := S.image (fun C : Lattice n => C.val)
  apply normalized_finite_energy_selection_varies D ρ hρ a ha T ?_ coordinateSize ?_
  · intro C hC
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC
    exact C.property.1
  · intro t ht
    obtain ⟨C, hC, heq⟩ := hS (curve t) (Set.mem_image_of_mem curve ht)
    refine ⟨C.val, Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_⟩
    exact heq

/-- The actual lattice-size shell coloring has uniform confinement for
degree-bounded polynomial curves. This theorem has no abstract hypotheses
on the size function: continuity and nonconstancy are proved above. -/
theorem actual_size_curve_confinement (D : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : OffDiagonal n → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ k : ℕ, k < M → ‖coefficientCurve D a k‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (coordinateSize (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ :=
  polynomial_curve_confinement_from_omitted_color D ρ hρ hρhalf coordinateSize
    continuous_coordinateSize (normalized_coordinateSize_varies D ρ hρ) r hr

/-- Read the strictly-upper coordinates of a matrix. -/
def matrixCoordinates {R : Type*} (A : Matrix (Fin n) (Fin n) R) : OffDiagonal n → R :=
  fun ij => A ij.val.1 ij.val.2

theorem coordinateMatrix_matrixCoordinates {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    coordinateMatrix (matrixCoordinates A) = A := by
  ext i j
  by_cases hij : i < j
  · simp [coordinateMatrix, matrixCoordinates, hij]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [coordinateMatrix, hij, ne_of_gt hji, hA.1 i j hji]
    · subst j
      simp [coordinateMatrix, hA.2 i]

theorem coefficientPolynomial_of_coeff (D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ D) :
    coefficientPolynomial D (fun j => p.coeff (j : ℕ)) = p := by
  classical
  ext j
  by_cases hj : j < D + 1
  · simp only [coefficientPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · rw [coefficientPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

def matrixCoefficients (D : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ[X]) :
    OffDiagonal n → Fin (D + 1) → ℝ := fun ij j => (Q ij.val.1 ij.val.2).coeff j

theorem coefficientCurve_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coefficientCurve D (matrixCoefficients D Q) t = matrixCoordinates (evalMat Q t) := by
  funext ij
  have hp := coefficientPolynomial_of_coeff D (Q ij.val.1 ij.val.2)
    (hdeg ij.val.1 ij.val.2 ij.property)
  have he := congrArg (fun p : ℝ[X] => p.eval t) hp
  simpa only [coefficientPolynomial_eval, coefficientCurve, matrixCoefficients,
    matrixCoordinates, evalMat] using he

theorem coordinateSize_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coordinateSize (coefficientCurve D (matrixCoefficients D Q) t) = size (evalMat Q t) := by
  rw [coefficientCurve_matrixCoefficients D Q hdeg t, coordinateSize,
    coordinateMatrix_matrixCoordinates _ (unitUpper_evalMat Q hQ t)]

/-- Matrix version of the confinement step in Proposition 3.7. A fixed
initial block of half-unit representatives and one omitted shell color
force all strictly-upper entries into `[-3/4,3/4]` on the entire real interval. -/
theorem actual_size_polynomial_matrix_confinement (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ,
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ∀ i j, i < j → |evalMat Q t i j| ≤ 3 / 4 := by
  obtain ⟨h, hh, M, hM, hconf⟩ :=
    actual_size_curve_confinement (n := n) D (1 / 4) (by norm_num) (by norm_num) r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hsamples c hc homit t ht i j hij
  have hsamples' : ∀ k : ℕ, k < M →
      ‖coefficientCurve D (matrixCoefficients D Q) k‖ ≤ 1 / 2 := by
    intro k hk
    rw [coefficientCurve_matrixCoefficients D Q hdeg]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro ij
    exact hsamples k hk ij.val.1 ij.val.2 ij.property
  have homit' : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (coordinateSize (coefficientCurve D (matrixCoefficients D Q) j) / h) %
        (r : ℤ) ≠ c := by
    simpa only [coordinateSize_matrixCoefficients D Q hQ hdeg] using homit
  have hbound := hconf (matrixCoefficients D Q) J hsamples' c hc homit' t ht
  rw [coefficientCurve_matrixCoefficients D Q hdeg] at hbound
  have hcoord := (norm_le_pi_norm (matrixCoordinates (evalMat Q t))
    (⟨(i, j), hij⟩ : OffDiagonal n)).trans hbound
  norm_num [matrixCoordinates, Real.norm_eq_abs] at hcoord ⊢
  exact hcoord

/-- The same actual shell coloring simultaneously bounds every prescribed
positive leading degree by `O(J⁻ʷ)`. A degree smaller than `w` is allowed,
in which case the extracted coefficient is zero. -/
theorem actual_size_polynomial_matrix_coefficient_bound (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ i j, i < j → ∀ w : ℕ, 0 < w → (Q i j).natDegree ≤ w →
            |(Q i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w := by
  obtain ⟨h, hh, M, hM, hconf⟩ := actual_size_polynomial_matrix_confinement (n := n) D r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hJ hsamples c hc homit i j hij w hw hdegw
  apply abs_coeff_le_of_bounded_interval (Q i j) w hdegw hw J (3 / 4) hJ
  intro t ht
  exact hconf Q hQ hdeg J hsamples c hc homit t ht i j hij

end NilBohr.ActualSizeColoring
