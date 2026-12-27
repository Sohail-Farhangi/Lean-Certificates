module
public import Revision.Rows

/-! The center of the special unitary group is scalar. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {q : ℕ} {A : SU q}

theorem central_entries (h : ∀ x, A*x = x*A) {i j : Fin q} (hne : i ≠ j) :
    A.val i j = 0 ∧ A.val i i = A.val j j := by
  let S := slot hne
  have e (M : SU 2) : A.val i i * M.val 0 1 + A.val i j * M.val 1 1 =
      M.val 0 0 * A.val i j + M.val 0 1 * A.val j j :=
    (S.col M A i 1).symm.trans ((congrArg (fun X : SU q => X.val i j) (h (S.atPair M))).trans
      (S.row M A 0 j))
  have e₀ := e (givens Complex.I 0 (by simp))
  have e₁ := e (givens 0 1 (by simp))
  simp [givens] at e₀ e₁
  refine ⟨?_,e₁⟩
  have hv : A.val i j * Complex.I = 0 := by linear_combination -e₀ / 2
  exact (mul_eq_zero.mp hv).resolve_right Complex.I_ne_zero

theorem scalar_form [NeZero q] {m : ℕ} (h : ∀ x, A*x = x*A) (hc : A^m = 1) :
    ∃ z : ℂ, A.val = z • (1 : Mat q) ∧ z^q = 1 ∧ z^m = 1 := by
  let z := A.val 0 0
  have he : A.val = z • (1 : Mat q) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    by_cases eq : i = j
    · rw [ite_eq_left eq,eq,mul_one]
      by_cases h₀ : j = 0
      · rw [h₀]
      exact (central_entries h h₀).2
    rw [ite_eq_right eq,mul_zero,(central_entries h eq).1]
  refine ⟨z,he,?_,?_⟩
  · have ha := determinant A
    simpa [he,det_smul] using ha
  have hp : A.val^m = 1 := (SubmonoidClass.coe_pow A m).symm.trans
    (congrArg (fun B : SU q => B.val) hc)
  rw [he,smul_pow,one_pow] at hp
  simpa using congrArg (fun B : Mat q => B 0 0) hp

end Katznelson.CentralShift
end
