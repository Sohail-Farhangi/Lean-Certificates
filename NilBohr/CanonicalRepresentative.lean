module

public import NilBohr.PolynomialRounding
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Half-open-box representatives for upper unitriangular matrices

Integer unitriangular right corrections put every strict upper coordinate
in a prescribed half-open interval of length one. This is the elementary
triangular coordinate construction; no quotient-space theorem is assumed.
-/

@[expose] public section

noncomputable section

namespace NilBohr.CanonicalRepresentative

open Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

def InUnitBox (lo A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i < j → A i j ∈ Set.Ico (lo i j) (lo i j + 1)

theorem shifted_floor_mem_Ico (x lo : ℝ) :
    x - (⌊x - lo⌋ : ℝ) ∈ Set.Ico lo (lo + 1) := by
  constructor
  · linarith [Int.floor_le (x - lo)]
  · linarith [Int.lt_floor_add_one (x - lo)]

theorem integralMatrix_one : IntegralMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j
  by_cases hij : i = j
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.zero

/-- Existence of a right integer unitriangular correction into any translated
half-open unit box. Choosing every lower endpoint to be `-1/2` gives the
centered fundamental-domain convention. -/
theorem correction_exists (A lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ InUnitBox lo (A * C) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        (A * C) i j ∈ Set.Ico (lo i j) (lo i j + 1) := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, integralMatrix_one, ?_⟩
      intro i j hrow hij
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hiC, hbC⟩ := ih
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        if i.val + g + 1 = n then
          if i < j then - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp only [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        simp only [C']
        split_ifs with hrow hij
        · exact (IsIntegralReal.intCast _).neg
        · exact hiC i j
        · exact hiC i j
      · intro i j hrow hij
        have hmatch : ∀ k, i < k → C' k j = C k j := by
          intro k hik
          have hik' : i.val < k.val := hik
          have hk : ¬ k.val + g + 1 = n := by omega
          simp [C', hk]
        have hsplit := mul_entry_sub_eq A C' C hA i j hmatch
        by_cases hnew : i.val + g + 1 = n
        · have hc : C' i j = - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) := by
            simp [C', hnew, hij]
          rw [hc] at hsplit
          have heq : (A * C') i j =
              ((A * C) i j - C i j) -
                (⌊((A * C) i j - C i j) - lo i j⌋ : ℝ) := by linarith
          rw [heq]
          exact shifted_floor_mem_Ico _ _
        · have hc : C' i j = C i j := by simp [C', hnew]
          rw [hc] at hsplit
          have heq : (A * C') i j = (A * C) i j := by linarith
          rw [heq]
          exact hbC i j (by omega) hij
  obtain ⟨C, hC, hiC, hbC⟩ := hstage n
  exact ⟨C, hC, hiC, fun i j hij => hbC i j (by omega) hij⟩

end NilBohr.CanonicalRepresentative
