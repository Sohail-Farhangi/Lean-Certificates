module

public import NilBohr.CanonicalRepresentatives
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-!
# The sum-of-squares size function on the unitriangular quotient

The size is the infimum, over integer unitriangular right corrections, of
the sum of squares of strict upper entries. Finite sublevel sets will turn
this infimum into a locally finite minimum.
-/

@[expose] public section

noncomputable section

namespace NilBohr.SizeFunction

open Matrix WeightedMatrices PolynomialRounding CanonicalRepresentative
open scoped BigOperators Topology

variable {n : ℕ}

abbrev Lattice (n : ℕ) :=
  {C : Matrix (Fin n) (Fin n) ℝ // UnitUpper C ∧ IntegralMatrix C}

abbrev Unitriangular (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℝ // UnitUpper A}

def latticeOne (n : ℕ) : Lattice n :=
  ⟨1, unitUpper_one, integralMatrix_one⟩

instance : Inhabited (Lattice n) := ⟨latticeOne n⟩

def energy (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (A i j) ^ 2 else 0

def size (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ C : Lattice n, energy (A * C.val)

theorem energy_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ energy A := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem continuous_energy : Continuous (energy (n := n)) := by
  unfold energy
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  split_ifs <;> fun_prop

theorem entry_sq_le_energy (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (hij : i < j) : (A i j) ^ 2 ≤ energy A := by
  have h₁ : (A i j) ^ 2 ≤ ∑ k : Fin n, if i < k then (A i k) ^ 2 else 0 := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
      show 0 ≤ (if i < k then (A i k) ^ 2 else 0) by split_ifs <;> positivity)
      (Finset.mem_univ j)
    simpa only [hij, ite_eq_left] using h
  apply h₁.trans
  unfold energy
  apply Finset.single_le_sum (f := fun k : Fin n =>
    ∑ l : Fin n, if k < l then (A k l) ^ 2 else 0)
  · intro k hk
    apply Finset.sum_nonneg
    intro l hl
    split_ifs <;> positivity
  · exact Finset.mem_univ i

theorem entry_abs_le_energy_add_one (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n) : |A i j| ≤ energy A + 1 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hs := entry_sq_le_energy A i j hij
    have hsq := sq_nonneg (|A i j| - 1)
    have ha := abs_nonneg (A i j)
    have heq := sq_abs (A i j)
    nlinarith
  · subst j
    simpa [hA.2 i] using energy_nonneg A
  · simp only [hA.1 i j hji, abs_zero]
    linarith [energy_nonneg A]

theorem det_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hA.1]
  simp [hA.2]

theorem adjugate_mul_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, det_eq_one A hA, one_smul]

/-- The integer points of a bounded real interval form a finite set. -/
theorem finite_integral_interval (B : ℝ) :
    Set.Finite {x : ℝ | IsIntegralReal x ∧ |x| ≤ B} := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hfinite : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  apply (hfinite.image (fun z : ℤ => (z : ℝ))).subset
  rintro x ⟨⟨z, rfl⟩, hx⟩
  refine ⟨z, ?_, rfl⟩
  have hz : |(z : ℝ)| ≤ (N : ℝ) := hx.trans hN.le
  constructor
  · exact_mod_cast (abs_le.mp hz).1
  · exact_mod_cast (abs_le.mp hz).2

/-- Entrywise bounded integer unitriangular matrices form a finite set. -/
theorem finite_lattice_box (B : ℝ) :
    Set.Finite {C : Lattice n | ∀ i j, |C.val i j| ≤ B} := by
  have hrow : Set.Finite {f : Fin n → ℝ |
      ∀ j, IsIntegralReal (f j) ∧ |f j| ≤ B} :=
    Set.Finite.pi' (fun _ => finite_integral_interval B)
  have hmatrix : Set.Finite {C : Matrix (Fin n) (Fin n) ℝ |
      ∀ i j, IsIntegralReal (C i j) ∧ |C i j| ≤ B} :=
    Set.Finite.pi' (fun _ => hrow)
  have hpre := Set.Finite.preimage (f := fun C : Lattice n => C.val)
    Subtype.val_injective.injOn hmatrix
  apply hpre.subset
  intro C hC i j
  exact ⟨C.property.2 i j, hC i j⟩

def adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A.adjugate i j|

theorem continuous_adjugateBudget : Continuous (adjugateBudget (n := n)) := by
  unfold adjugateBudget
  fun_prop

theorem row_sum_le_adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |A.adjugate i j| ≤ adjugateBudget A := by
  unfold adjugateBudget
  apply Finset.single_le_sum (f := fun k : Fin n => ∑ j : Fin n, |A.adjugate k j|)
  · intro k hk
    exact Finset.sum_nonneg (fun j hj => abs_nonneg _)
  · exact Finset.mem_univ i

/-- A low-energy correction is entrywise bounded by the adjugate of the
original matrix. This gives a finite set of candidates uniformly on bounded
sets of matrices and adjugates. -/
theorem correction_entry_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (C : Lattice n) (B K : ℝ)
    (henergy : energy (A * C.val) ≤ B) (hadj : adjugateBudget A ≤ K)
    (i j : Fin n) : |C.val i j| ≤ K * (B + 1) := by
  have hB : 0 ≤ B := (energy_nonneg _).trans henergy
  have hAC : UnitUpper (A * C.val) := unitUpper_mul A C.val hA C.property.1
  have hcancel : A.adjugate * (A * C.val) = C.val := by
    rw [← Matrix.mul_assoc, adjugate_mul_eq_one A hA, Matrix.one_mul]
  calc
    |C.val i j| = |∑ k, A.adjugate i k * (A * C.val) k j| := by
      rw [← Matrix.mul_apply, hcancel]
    _ ≤ ∑ k, |A.adjugate i k * (A * C.val) k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |A.adjugate i k| * |(A * C.val) k j| := by simp only [abs_mul]
    _ ≤ ∑ k, |A.adjugate i k| * (B + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (entry_abs_le_energy_add_one _ hAC k j).trans (by linarith)
    _ = (∑ k, |A.adjugate i k|) * (B + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ K * (B + 1) := mul_le_mul_of_nonneg_right
      ((row_sum_le_adjugateBudget A i).trans hadj) (by linarith)

theorem finite_energy_sublevel (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B : ℝ) :
    Set.Finite {C : Lattice n | energy (A * C.val) ≤ B} := by
  apply (finite_lattice_box (adjugateBudget A * (B + 1))).subset
  intro C hC i j
  exact correction_entry_bound A hA C B (adjugateBudget A) hC le_rfl i j

theorem energy_range_bddBelow (A : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (Set.range (fun C : Lattice n => energy (A * C.val))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, rfl⟩
  exact energy_nonneg _

theorem size_le (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    size A ≤ energy (A * C.val) := ciInf_le (energy_range_bddBelow A) C

theorem size_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ size A :=
  le_ciInf (fun _C => energy_nonneg _)

/-- The defining infimum is attained. The finite-sublevel argument does not
use any unproved lattice compactness or quotient theorem. -/
theorem exists_minimizer (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    ∃ C : Lattice n, size A = energy (A * C.val) := by
  classical
  let S := {C : Lattice n | energy (A * C.val) ≤ energy A}
  have hS : S.Finite := finite_energy_sublevel A hA (energy A)
  have hSne : S.Nonempty := by
    refine ⟨latticeOne n, ?_⟩
    change energy (A * (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ energy A
    simp
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image S
    (fun D : Lattice n => energy (A * D.val)) hS hSne
  refine ⟨C, le_antisymm (size_le A C) ?_⟩
  apply le_ciInf
  intro D
  by_cases hD : energy (A * D.val) ≤ energy A
  · exact hmin D hD
  · exact hC.trans (le_of_not_ge hD)

theorem exists_minimizer_in_box (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B K : ℝ)
    (henergy : energy A ≤ B) (hadj : adjugateBudget A ≤ K) :
    ∃ C : Lattice n, (∀ i j, |C.val i j| ≤ K * (B + 1)) ∧
      size A = energy (A * C.val) := by
  obtain ⟨C, hC⟩ := exists_minimizer A hA
  refine ⟨C, ?_, hC⟩
  apply correction_entry_bound A hA C B K _ hadj
  rw [← hC]
  exact (size_le A (latticeOne n)).trans (by simpa [latticeOne] using henergy)

/-- One finite set of lattice corrections contains a minimizer at every
point of a compact set of unitriangular matrices. -/
theorem finite_selection_on_compact (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (hK : IsCompact K) (hunit : ∀ A ∈ K, UnitUpper A) :
    ∃ s : Finset (Lattice n), ∀ A ∈ K,
      ∃ C ∈ s, size A = energy (A * C.val) := by
  classical
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_energy.continuousOn
  obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_adjugateBudget.continuousOn
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ T * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  refine ⟨hS.toFinset, ?_⟩
  intro A hA
  obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box A (hunit A hA) B T
    (hB (Set.mem_image_of_mem energy hA))
    (hT (Set.mem_image_of_mem adjugateBudget hA))
  exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩

/-- Whenever one finite set contains a minimizer, the size equals the usual
finite minimum over that set. -/
theorem size_eq_finset_inf (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Lattice n)) (hs : s.Nonempty)
    (hselect : ∃ C ∈ s, size A = energy (A * C.val)) :
    size A = s.inf' hs (fun C => energy (A * C.val)) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ (fun C hC => size_le A C)
  · obtain ⟨C, hC, heq⟩ := hselect
    rw [heq]
    exact Finset.inf'_le _ hC

/-- The size function is continuous along every continuous family of
unitriangular matrices. Locally, an explicit bound on the adjugate and on
the identity-correction energy leaves only finitely many candidates. -/
theorem continuous_size_comp {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hunit : ∀ x, UnitUpper (A x)) : Continuous (fun x => size (A x)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  let B := energy (A x) + 1
  let K := adjugateBudget (A x) + 1
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ K * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  let s := hS.toFinset
  have hselect : ∀ y, energy (A y) ≤ B → adjugateBudget (A y) ≤ K →
      ∃ C ∈ s, size (A y) = energy (A y * C.val) := by
    intro y hyE hyK
    obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box (A y) (hunit y) B K hyE hyK
    exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩
  have hs : s.Nonempty := by
    obtain ⟨C, hC, _⟩ := hselect x (by dsimp [B]; linarith) (by dsimp [K]; linarith)
    exact ⟨C, hC⟩
  have hbounds : ∀ᶠ y in 𝓝 x, energy (A y) ≤ B ∧ adjugateBudget (A y) ≤ K := by
    apply Filter.Eventually.and
    · exact (continuous_energy.comp hA).continuousAt.eventually_le_const
        (by dsimp [B]; linarith)
    · exact (continuous_adjugateBudget.comp hA).continuousAt.eventually_le_const
        (by dsimp [K]; linarith)
  have hlocal : (fun y => size (A y)) =ᶠ[𝓝 x]
      (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    filter_upwards [hbounds] with y hy
    exact size_eq_finset_inf (A y) s hs (hselect y hy.1 hy.2)
  have hcont : Continuous (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    apply Continuous.finset_inf'_apply hs
    intro C hC
    exact continuous_energy.comp (hA.matrix_mul continuous_const)
  exact hcont.continuousAt.congr_of_eventuallyEq hlocal

theorem continuous_size : Continuous (fun A : Unitriangular n => size A.val) :=
  continuous_size_comp Subtype.val continuous_subtype_val (fun A => A.property)

theorem size_le_size_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size A ≤ size (A * B.val) := by
  apply le_ciInf
  intro C
  let BC : Lattice n := ⟨B.val * C.val,
    unitUpper_mul _ _ B.property.1 C.property.1,
    integralMatrix_mul _ _ B.property.2 C.property.2⟩
  simpa only [BC, Matrix.mul_assoc] using size_le A BC

/-- Right multiplication by an integral unitriangular matrix does not change
the size. Thus the function genuinely descends to the right lattice quotient. -/
theorem size_mul_lattice (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size (A * B.val) = size A := by
  apply le_antisymm _ (size_le_size_mul A B)
  obtain ⟨C, hC, hiC, hBC⟩ :=
    integral_unitUpper_rightInverse B.val B.property.1 B.property.2
  calc
    size (A * B.val) ≤ size ((A * B.val) * C) :=
      size_le_size_mul (A * B.val) ⟨C, hC, hiC⟩
    _ = size A := by rw [Matrix.mul_assoc, hBC, Matrix.mul_one]

/-- A dimension-only upper bound, obtained from the centered canonical
representative. The bound counts all `n²` slots, so is deliberately slightly
weaker than counting only the strict upper slots. -/
theorem size_le_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) : size A ≤ (n : ℝ) ^ 2 / 4 := by
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        have hb := hbC i j hij
        change -(1 / 2 : ℝ) ≤ (A * C) i j ∧
          (A * C) i j < -(1 / 2 : ℝ) + 1 at hb
        nlinarith [sq_nonneg ((A * C) i j + 1 / 2),
          mul_nonneg (show 0 ≤ (A * C) i j + 1 / 2 by linarith)
            (show 0 ≤ 1 / 2 - (A * C) i j by linarith)]
      · simp [hij]
    _ = (n : ℝ) ^ 2 / 4 := by simp; ring

/-- The ambient double sum is exactly the sum over strict upper coordinates. -/
theorem energy_eq_sum_strictUpper (A : Matrix (Fin n) (Fin n) ℝ) :
    energy A = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
      (A ij.val.1 ij.val.2) ^ 2 := by
  classical
  unfold energy
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    if ij.1 < ij.2 then (A ij.1 ij.2) ^ 2 else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact upper bound `ν / 4` from the paper, where `ν` is the
number of strict upper-triangular coordinates, not the number of matrix slots. -/
theorem size_le_strictUpper_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    size A ≤ (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
  classical
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
        ((A * C) ij.val.1 ij.val.2) ^ 2 := energy_eq_sum_strictUpper _
    _ ≤ ∑ _ij : {ij : Fin n × Fin n // ij.1 < ij.2}, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      have hb := hbC ij.val.1 ij.val.2 ij.property
      change -(1 / 2 : ℝ) ≤ (A * C) ij.val.1 ij.val.2 ∧
        (A * C) ij.val.1 ij.val.2 < -(1 / 2 : ℝ) + 1 at hb
      nlinarith [mul_nonneg
        (show 0 ≤ (A * C) ij.val.1 ij.val.2 + 1 / 2 by linarith)
        (show 0 ≤ 1 / 2 - (A * C) ij.val.1 ij.val.2 by linarith)]
    _ = (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
      simp [div_eq_mul_inv]

end NilBohr.SizeFunction
