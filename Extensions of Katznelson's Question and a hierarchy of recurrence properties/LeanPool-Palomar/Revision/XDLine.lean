module
public import Revision.XICoeffs

/-! The ordinary chain rule along an affine line, without any analytic assumptions on the coefficients. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

def line (x h : L → A) : MvPolynomial L A →ₐ[A] MvPolynomial Unit A :=
  aeval (fun i => C (x i) + C (h i) * X ())

theorem eval_line (x h : L → A) (t : A) (p : MvPolynomial L A) :
    eval (fun _ => t) (line x h p) = eval (fun i => x i + h i * t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [line]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,ha]
    simp [line]

theorem line_rule [Fintype L] (x h : L → A) (p : MvPolynomial L A) :
    eval (fun _ => 0) (pderiv () (line x h p)) =
      ∑ i, h i * eval x (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [line]
  | add a b ha hb => simp only [map_add,ha,hb,mul_add,Finset.sum_add_distrib]
  | mul_X a j ha =>
    rw [map_mul,pderiv_mul,map_add,map_mul,map_mul,ha,eval_line,eval_line]
    simp only [pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib]
    simp only [← mul_assoc,← Finset.sum_mul]
    simp [line,pderiv_X,Pi.single_apply]
    ring


end Katznelson.Substitutions
end
