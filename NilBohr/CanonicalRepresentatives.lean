module

public import NilBohr.WeightedMatrices
public import NilBohr.CanonicalRepresentative
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer reduction of unitriangular matrices

The first theorem is the backward-substitution construction for a single
column. All bounds use the exact half-open interval [-1/2,1/2).
-/

@[expose] public section

noncomputable section

namespace NilBohr

open scoped BigOperators
open WeightedMatrices
open PolynomialRounding CanonicalRepresentative

theorem centered_round_bounds (x : ℝ) :
    -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) < 1 / 2 := by
  have h₁ := round_le_add_half x
  have h₂ := sub_half_lt_round x
  constructor <;> linarith

/-- Backward substitution with integer rounding for an arbitrary affine
upper-unitriangular system. -/
theorem integer_reduce_upper (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Upper A) (hdiag : ∀ i, A i i = 1) (b : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, ∀ i : Fin n,
      -(1 / 2 : ℝ) ≤ b i + ∑ k, A i k * (z k : ℝ) ∧
      b i + ∑ k, A i k * (z k : ℝ) < 1 / 2 := by
  induction n with
  | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
      let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.succ j.succ
      have hA' : Upper A' := by
        intro i j hji
        exact hA i.succ j.succ (by simpa using hji)
      have hdiag' : ∀ i, A' i i = 1 := fun i => hdiag i.succ
      obtain ⟨zt, hzt⟩ := ih A' hA' hdiag' (fun i => b i.succ)
      let x : ℝ := b 0 + ∑ k : Fin n, A 0 k.succ * (zt k : ℝ)
      let z : Fin (n + 1) → ℤ := Fin.cons (-round x) zt
      refine ⟨z, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have heq : b 0 + ∑ k, A 0 k * (z k : ℝ) = x - (round x : ℝ) := by
          rw [Fin.sum_univ_succ]
          simp only [z, Fin.cons_zero, Fin.cons_succ, Int.cast_neg, hdiag, one_mul]
          dsimp [x]
          ring
        rw [heq]
        exact centered_round_bounds x
      · have hzero : A j.succ 0 = 0 := hA j.succ 0 (Fin.succ_pos j)
        simpa only [Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
          hzero, zero_mul, zero_add, A'] using hzt j

theorem integralMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) (hB : IntegralMatrix B) : IntegralMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsIntegralReal.sum _ _ (fun k _ => (hA i k).mul (hB k j))

/-- An integral unitriangular matrix has an integral unitriangular right inverse.
This follows directly from reduction into [0,1), so no Lie/group theorem is
needed. -/
theorem integral_unitUpper_rightInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hiA : IntegralMatrix A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ A * C = 1 := by
  obtain ⟨C, hC, hiC, hbox⟩ := correction_exists A 0 hA
  refine ⟨C, hC, hiC, ?_⟩
  have hAC := unitUpper_mul A C hA hC
  have hiAC := integralMatrix_mul A C hiA hiC
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using hAC.2 i
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hb := hbox i j hij'
      have hlo : 0 ≤ (A * C) i j := by simpa using hb.1
      have hhi : (A * C) i j < 1 := by simpa using hb.2
      have hz : (A * C) i j = 0 :=
        (hiAC i j).eq_zero_of_abs_lt_one (by rw [abs_of_nonneg hlo]; exact hhi)
      simpa [hij] using hz
    · simpa [hij] using hAC.1 i j hji

/-- Uniqueness of the integer correction into the chosen half-open unit box.
This also proves uniqueness of the canonical representative, with no generic
quotient-space or fundamental-domain result assumed. -/
theorem canonical_correction_unique {n : ℕ}
    (A B C lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hB : UnitUpper B) (hC : UnitUpper C)
    (hiB : IntegralMatrix B) (hiC : IntegralMatrix C)
    (hbB : InUnitBox lo (A * B)) (hbC : InUnitBox lo (A * C)) : B = C := by
  have hstage : ∀ g : ℕ, ∀ i j : Fin n, n ≤ i.val + g → B i j = C i j := by
    intro g
    induction g with
    | zero =>
        intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
        intro i j hi
        by_cases hij : i = j
        · subst j
          rw [hB.2 i, hC.2 i]
        · rcases lt_or_gt_of_ne hij with hij' | hji
          · have hmatch : ∀ k, i < k → B k j = C k j := by
              intro k hik
              exact ih k j (by have hval : i.val < k.val := hik; omega)
            have hsplit := mul_entry_sub_eq A B C hA i j hmatch
            have hbb := hbB i j hij'
            have hbc := hbC i j hij'
            have hsmall : |B i j - C i j| < 1 := by
              apply abs_lt.mpr
              constructor <;> linarith [hbb.1, hbb.2, hbc.1, hbc.2]
            exact sub_eq_zero.mp (((hiB i j).sub (hiC i j)).eq_zero_of_abs_lt_one hsmall)
          · rw [hB.1 i j hji, hC.1 i j hji]
  ext i j
  exact hstage n i j (by omega)

end NilBohr
