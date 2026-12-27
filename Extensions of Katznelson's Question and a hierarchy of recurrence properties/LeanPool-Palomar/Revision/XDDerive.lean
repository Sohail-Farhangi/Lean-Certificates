module
public import Revision.XDLine
public import Revision.XDOperate

/-! Directional derivatives preserve each linear constraint valid along a rational line. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

variable [Fintype L] [Algebra ℚ A]
theorem direct_mem (x v : L → A) (p : MvPolynomial L A) (U : Submodule ℚ A)
    (h : ∀ t : ℚ, eval (fun i => x i + v i * algebraMap ℚ A t) p ∈ U) :
    eval x ((directOp v).val p) ∈ U := by
  have hc := coeff_mem U (line x v p) (fun t => by
    have e : (fun i => algebraMap ℚ A (t i)) = (fun _ : Unit => algebraMap ℚ A (t ())) :=
      by funext i; cases i; rfl
    rw [e,eval_line]
    exact h _) (Finsupp.single () 1)
  have he := line_rule x v p
  rw [eval_zero'] at he
  change (pderiv () (line x v p)).coeff 0 = _ at he
  simp only [coeff_pderiv,zero_add,Finsupp.zero_apply,Nat.cast_zero,mul_one] at he
  rw [he] at hc
  simp only [directOp,op_sum,op_smul,diff_apply,map_sum]
  simpa only [Algebra.smul_def,map_mul,algebraMap_eq,eval_C] using hc


end Katznelson.Substitutions
end
