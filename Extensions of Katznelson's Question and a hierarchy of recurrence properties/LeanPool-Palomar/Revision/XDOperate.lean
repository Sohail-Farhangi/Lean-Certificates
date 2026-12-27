module
public import Revision.XDAlgebra

/-! Constant-coefficient differential operators act through a commutative algebra, including scalar sums. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

theorem op_add (u v : Ops L A) (p : MvPolynomial L A) :
    (u + v).val p = u.val p + v.val p := rfl
theorem op_smul (r : A) (u : Ops L A) (p : MvPolynomial L A) :
    (r • u).val p = r • u.val p := rfl
theorem op_mul (u v : Ops L A) (p : MvPolynomial L A) :
    (u * v).val p = u.val (v.val p) := rfl
theorem op_one (p : MvPolynomial L A) : (1 : Ops L A).val p = p := rfl
theorem op_sum (u : I → Ops L A) (D : Finset I) (p : MvPolynomial L A) :
    (∑ i ∈ D, u i).val p = ∑ i ∈ D, (u i).val p := by
  classical
  induction D using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i D hi ih => rw [sum_insert hi,sum_insert hi,op_add,ih]

def directOp [Fintype L] (v : L → A) : Ops L A :=
  ∑ i, v i • diffOp A i


end Katznelson.Substitutions
end
