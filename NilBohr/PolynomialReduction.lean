module

public import NilBohr.ReverseModels

/-!
# Reducing the coefficients of polynomial matrix orbits

Upon right multiplication by a unitriangular polynomial with integral
coefficients, every entry of a weighted polynomial matrix has coefficients
in the unit interval. This operation preserves the degree bounds and the
size sequence at all integer times. The proof runs up the rows and reduces
all coefficients of a given entry at once.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PolynomialReduction

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns

variable {n : ℕ}

abbrev PMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ[X]

/-- Reduce all coefficients of a polynomial modulo the integers. -/
theorem coefficient_reduction (p : ℝ[X]) (D : ℕ) (hp : p.natDegree ≤ D) :
    ∃ c : ℝ[X], c.natDegree ≤ D ∧ (∀ z : ℤ, IsIntegralReal (c.eval z)) ∧
      ∀ j : ℕ, (p + c).coeff j ∈ Set.Icc (0 : ℝ) 1 := by
  let v : Fin (D+1) → ℝ := fun j => -(⌊p.coeff j⌋ : ℝ)
  let c := coefficientPolynomial D v
  have hc : c.natDegree ≤ D := coefficientPolynomial_natDegree_le _ _
  refine ⟨c, hc, ?_, ?_⟩
  · intro z
    rw [show c = coefficientPolynomial D v from rfl, coefficientPolynomial_eval]
    apply IsIntegralReal.sum
    intro j _
    exact (IsIntegralReal.intCast _).neg.mul ⟨z ^ (j : ℕ), by push_cast; rfl⟩
  · intro j
    rw [coeff_add]
    by_cases hj : j < D+1
    · have cv : c.coeff j = -(⌊p.coeff j⌋ : ℝ) :=
        coefficientPolynomial_coeff D v ⟨j,hj⟩
      rw [cv]
      constructor <;> linarith [Int.floor_le (p.coeff j), Int.lt_floor_add_one (p.coeff j)]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show c.natDegree < j by omega)]
      norm_num

/-- The dependency of an entry in the right product is triangular. -/
theorem split_entry (A B C : PMat n) (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j = ((A * C) i j - C i j) + B i j := by
  have he : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- A polynomial matrix with the specified degree bounds has an equivalent
representative with all strict upper coefficients in the unit interval. -/
theorem bounded_correction (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, i < j → ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
  have stage : ∀ g : ℕ, ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, n ≤ i.val + g → i < j →
        ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, degreeBound_one a, integerValued_one, ?_⟩
      intro i j hrow
      have := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hdC, hiC, hc⟩ := ih
      let p (i j : Fin n) := (A * C) i j - C i j
      have hm (i j : Fin n) : (p i j).natDegree ≤ a j - a i :=
        (natDegree_sub_le _ _).trans
          (max_le (degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC i j) (hdC i j))
      choose c hdeg hint hred using fun i j => coefficient_reduction (p i j) _ (hm i j)
      let B : PMat n := fun i j =>
        if i.val + g + 1 = n ∧ i < j then c i j else C i j
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp [B, not_lt_of_ge hji.le, hC.1 i j hji]
        · intro i
          simp [B, hC.2 i]
      · intro i j
        unfold B
        split
        · exact hdeg i j
        · exact hdC i j
      · intro z i j
        change IsIntegralReal ((B i j).eval z)
        unfold B
        split
        · exact hint i j z
        · exact hiC z i j
      · intro i j hrow hij k
        have hmatch (l : Fin n) (hil : i < l) : B l j = C l j := by
          have hil' : i.val < l.val := hil
          have hv : l.val + g + 1 ≠ n := by omega
          simp [B, hv]
        rw [split_entry A B C hA i j hmatch]
        by_cases hnew : i.val + g + 1 = n
        · rw [show B i j = c i j from ite_eq_left ⟨hnew,hij⟩]
          exact hred i j k
        · rw [show B i j = C i j from ite_eq_right (fun h => hnew h.1), sub_add_cancel]
          exact hc i j (by omega) hij k
  obtain ⟨C, hC, hdC, hiC, hc⟩ := stage n
  exact ⟨C, hC, hdC, hiC, fun i j h => hc i j (by omega) h⟩

/-- Coefficient reduction preserves all integer-time sizes. -/
theorem normalize (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ Q : PMat n, UnitUpper Q ∧ DegreeBound a Q ∧
      (∀ i j, i < j → ∀ k, (Q i j).coeff k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ z : ℤ, size (evalMat A z) = size (evalMat Q z) := by
  obtain ⟨C, hC, hdC, hiC, hc⟩ := bounded_correction a ha A hA hdA
  refine ⟨A * C, unitUpper_mul A C hA hC, degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC,
    hc, ?_⟩
  intro z
  rw [evalMat_mul]
  exact (size_mul_lattice _ ⟨_, unitUpper_evalMat C hC _, hiC z⟩).symm

end NilBohr.PolynomialReduction
