module
public import Revision.XIJet
public import Revision.XIIsolation

/-! Recover the zero-weight slot of every relation by using the nonconstant boundary condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {J : Type} [Fintype J] {g : R} {w : J → ℕ} {c : J → ℚ} {q : J → R} {s : J → Bool}

theorem recover_zero (hg : 0 < g.natDegree) (hw : ∀ j, w j ≠ 1)
    (hd : ∀ j, w j = 0 → g ∣ q j)
    (h : ∀ z : Jet ℚ, ∑ j, c j * entry (w j) (q j) (s j) z = 0) (x : ℚ) :
    ∑ j, (if s j = false ∧ w j = 0 then c j * (q j).eval x else 0) = 0 := by
  let v j := if s j = false ∧ w j = 0 then c j • q j else (0:R)
  have hdv : g ∣ ∑ j, v j := by
    apply Finset.dvd_sum
    intro j _
    unfold v
    split
    · next h => rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right (hd j h.2) _
    · exact dvd_zero _
  have hh : ∑ j, v j = 0 := by
    apply no_constant hg hdv
    apply Polynomial.funext
    intro t
    have he := h (t,0,0)
    simp only [fun j => entry_zero _ (hw j),mul_ite,mul_zero] at he
    simpa [v,apply_ite (Polynomial.eval _),apply_ite (Polynomial.derivative (R := ℚ)),Polynomial.eval_finsetSum,map_sum,Polynomial.eval_smul,smul_eq_mul] using he
  have hv := congrArg (Polynomial.eval x) hh
  simpa [v,apply_ite (Polynomial.eval _),apply_ite (Polynomial.derivative (R := ℚ)),Polynomial.eval_finsetSum,Polynomial.eval_smul,smul_eq_mul] using hv


end Katznelson.Substitutions
end
