module

public import NilBohr.PolynomialRounding
public import NilBohr.CoefficientCompactness
public import NilBohr.PolynomialOscillation
public import Mathlib.Topology.Instances.Matrix

/-!
# Polynomial energy and unitriangular coordinates

The sum of squares in the lattice-minimum size function cannot be constant
along a nonconstant polynomial unitriangular curve, even after multiplication
by any fixed unitriangular matrix. This supplies the algebraic part of
Lemma 3.4 and the coordinate chart needed for the normalized compact family.
-/

@[expose] public section

noncomputable section

namespace NilBohr.MatrixPolynomialOscillation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

/-- Coordinates strictly above the diagonal. -/
abbrev OffDiagonal (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- The standard affine coordinate chart of the unitriangular group. -/
def coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem unitUpper_coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : UnitUpper (coordinateMatrix x) := by
  constructor
  · intro i j hji
    simp [coordinateMatrix, not_lt_of_ge hji.le, ne_of_gt hji]
  · intro i
    simp [coordinateMatrix]

theorem coordinateMatrix_injective {R : Type*} [Zero R] [One R] :
    Function.Injective (coordinateMatrix (n := n) (R := R)) := by
  intro x y h
  funext ij
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) R => A ij.val.1 ij.val.2) h
  simpa only [coordinateMatrix, dite_eq_left ij.property] using he

theorem continuous_coordinateMatrix :
    Continuous (coordinateMatrix (n := n) (R := ℝ)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simpa only [coordinateMatrix, dite_eq_left hij] using
      (continuous_apply (⟨(i, j), hij⟩ : OffDiagonal n))
  · simp only [coordinateMatrix, dite_eq_right hij]
    exact continuous_const

/-- Right multiplication by a unitriangular matrix is injective. The proof
uses only triangular back-substitution, not a chosen inverse. -/
theorem mul_right_injective_unitUpper {R : Type*} [Ring R]
    (C : Matrix (Fin n) (Fin n) R) (hC : UnitUpper C) :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) R => A * C) := by
  have hzero : ∀ A : Matrix (Fin n) (Fin n) R, A * C = 0 → A = 0 := by
    intro A hA
    have hentry : ∀ m : ℕ, ∀ j : Fin n, j.val = m → ∀ i, A i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro j hj i
        have hm := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i j) hA
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at hm
        · simpa only [hC.2 j, mul_one, Matrix.zero_apply] using hm
        · intro k hk hkj
          by_cases hlt : k < j
          · rw [ih k.val (by have hk : k.val < j.val := hlt; omega) k rfl i, zero_mul]
          · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkj)
            rw [hC.1 k j hjk, mul_zero]
        · simp
    ext i j
    exact hentry j.val j rfl i
  intro A B h
  change A * C = B * C at h
  have hz : (A - B) * C = 0 := by rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp (hzero (A - B) hz)

def constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] := fun i j => Polynomial.C (C i j)

theorem unitUpper_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : UnitUpper C) : UnitUpper (constantMatrix C) := by
  constructor
  · intro i j hji
    simp [constantMatrix, hC.1 i j hji]
  · intro i
    simp [constantMatrix, hC.2 i]

@[simp] theorem evalMat_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    evalMat (constantMatrix C) t = C := by
  ext i j
  simp [constantMatrix, evalMat]

/-- Some strictly upper entry stays nonconstant after every fixed
unitriangular right translation of a nonconstant polynomial curve. -/
theorem exists_pos_natDegree_mul_constant
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    ∃ i j : Fin n, i < j ∧ 0 < ((Q * constantMatrix C) i j).natDegree := by
  by_contra! h
  apply huv
  apply mul_right_injective_unitUpper C hC
  change evalMat Q u * C = evalMat Q v * C
  suffices heq : evalMat (Q * constantMatrix C) u = evalMat (Q * constantMatrix C) v by
    simpa only [evalMat_mul, evalMat_constantMatrix] using heq
  have hprod := unitUpper_mul Q (constantMatrix C) hQ (unitUpper_constantMatrix C hC)
  ext i j
  by_cases hij : i < j
  · have hp := Polynomial.eq_C_of_natDegree_le_zero (h i j hij)
    change ((Q * constantMatrix C) i j).eval u = ((Q * constantMatrix C) i j).eval v
    rw [hp]
    simp only [Polynomial.eval_C]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [evalMat, hprod.1 i j hji]
    · subst j
      simp [evalMat, hprod.2 i]

/-- The polynomial whose values are the squared strictly-upper coordinate
norms used by the size function. -/
def energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) : ℝ[X] :=
  ∑ i, ∑ j, if i < j then (Q i j) ^ 2 else 0

theorem energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hQ : ∃ i j : Fin n, i < j ∧ 0 < (Q i j).natDegree) :
    0 < (energyPolynomial Q).natDegree := by
  classical
  let p : Fin n × Fin n → ℝ[X] := fun ij => if ij.1 < ij.2 then Q ij.1 ij.2 else 0
  have hp : ∃ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 < (p ij).natDegree := by
    obtain ⟨i, j, hij, hdeg⟩ := hQ
    exact ⟨(i, j), Finset.mem_univ _, by simpa [p, hij] using hdeg⟩
  have hid : energyPolynomial Q = ∑ ij : Fin n × Fin n, (p ij) ^ 2 := by
    simp only [energyPolynomial, Fintype.sum_prod_type, p]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hid]
  exact natDegree_sum_squares_pos Finset.univ p hp

theorem translated_energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    0 < (energyPolynomial (Q * constantMatrix C)).natDegree :=
  energyPolynomial_natDegree_pos _ (exists_pos_natDegree_mul_constant Q hQ C hC u v huv)

theorem eval_energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    (energyPolynomial Q).eval t =
      ∑ i, ∑ j, if i < j then (evalMat Q t i j) ^ 2 else 0 := by
  simp only [energyPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp [evalMat]

/-- Polynomial matrices associated to the coefficient chart. -/
def coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  coordinateMatrix (fun ij => coefficientPolynomial D (a ij))

theorem evalMat_coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (t : ℝ) :
    evalMat (coefficientMatrix D a) t = coordinateMatrix (coefficientCurve D a t) := by
  ext i j
  simp only [coefficientMatrix, evalMat, coordinateMatrix]
  split_ifs <;> simp [coefficientCurve, coefficientPolynomial_eval]

theorem normalized_coefficientMatrix_endpoints_distinct (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    evalMat (coefficientMatrix D a) 0 ≠ evalMat (coefficientMatrix D a) 1 := by
  intro heq
  rw [evalMat_coefficientMatrix, evalMat_coefficientMatrix] at heq
  have heq' := coordinateMatrix_injective heq
  have hnorm := ha.2
  rw [heq', sub_self, norm_zero] at hnorm
  linarith

/-- A finite selection of translated energy polynomials cannot stay
constant on any nondegenerate real interval. Continuity of the selection
is not needed for this purely algebraic assertion. -/
theorem finite_energy_selection_varies
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = ∑ i, ∑ j, if i < j then ((evalMat Q t * C) i j) ^ 2 else 0) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, F s ≠ F t := by
  have hpos : ∀ C ∈ S, 0 < (energyPolynomial (Q * constantMatrix C)).natDegree := by
    intro C hC
    exact translated_energyPolynomial_natDegree_pos Q hQ C (hS C hC) u v huv
  have hsel : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = (energyPolynomial (Q * constantMatrix C)).eval t := by
    intro t ht
    obtain ⟨C, hC, heq⟩ := hselect t ht
    refine ⟨C, hC, ?_⟩
    simpa only [eval_energyPolynomial, evalMat_mul, evalMat_constantMatrix] using heq
  have hn := finite_polynomial_selection_not_constant S
    (fun C => energyPolynomial (Q * constantMatrix C)) hpos a b hab F hsel
  by_contra! h
  apply hn
  refine ⟨F a, ?_⟩
  intro t ht
  exact (h a ⟨le_rfl, hab.le⟩ t ht).symm

/-- In the normalized coefficient family, the positive endpoint displacement
supplies the nonconstant-curve hypothesis in `finite_energy_selection_varies`. -/
theorem normalized_finite_energy_selection_varies
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (F : (OffDiagonal n → ℝ) → ℝ)
    (hselect : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ C ∈ S,
      F (coefficientCurve D a t) =
        ∑ i, ∑ j, if i < j then
          ((coordinateMatrix (coefficientCurve D a t) * C) i j) ^ 2 else 0) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      F (coefficientCurve D a u) ≠ F (coefficientCurve D a v) := by
  apply finite_energy_selection_varies (coefficientMatrix D a)
    (unitUpper_coordinateMatrix _) 0 1
    (normalized_coefficientMatrix_endpoints_distinct D ρ hρ a ha)
    S hS 0 1 zero_lt_one (fun t => F (coefficientCurve D a t))
  simpa only [evalMat_coefficientMatrix] using hselect

end NilBohr.MatrixPolynomialOscillation
