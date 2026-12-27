module
public import Revision.Special

/-! Unitary two-row operations with determinant one. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

def givens (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) : SU 2 :=
  ⟨!![a, -conj b; b, conj a], by
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff,Matrix.det_fin_two]
    have he : a * conj a + b * conj b = 1 := by
      rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,← Complex.ofReal_add,h,Complex.ofReal_one]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination he
    · simp
      linear_combination he⟩

theorem givens_cont {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ x, ‖a x‖^2 + ‖b x‖^2 = 1) :
    Continuous (fun x => givens (a x) (b x) (h x)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb.star.neg
  · exact hb
  exact ha.star

end Katznelson.CentralShift
end
