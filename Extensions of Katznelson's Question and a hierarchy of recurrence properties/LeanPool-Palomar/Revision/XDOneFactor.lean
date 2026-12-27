module
public import Revision.XDOperate

/-! A single partial derivative of a product supported in independent blocks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

theorem diff_prod_zero (k : L) (a : I → MvPolynomial L A) (D : Finset I)
    (hd : ∀ j ∈ D, pderiv k (a j) = 0) : pderiv k (∏ i ∈ D, a i) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [prod_insert hi,pderiv_mul,hd i (mem_insert_self ..),
      ih (fun j hj => hd j (mem_insert_of_mem hj)),zero_mul,mul_zero,add_zero]

theorem diff_prod_single [Fintype I] [DecidableEq I] (k : L) (a : I → MvPolynomial L A)
    (i : I) (hd : ∀ j, j ≠ i → pderiv k (a j) = 0) :
    pderiv k (∏ j, a j) = ∏ j, if j = i then pderiv k (a j) else a j := by
  rw [← mul_prod_erase _ a (mem_univ i),pderiv_mul,
    diff_prod_zero k a _ (fun j hj => hd j (mem_erase.mp hj).1),mul_zero,add_zero]
  symm
  rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl]
  exact congrArg (pderiv k (a i) * ·)
    (Finset.prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1)


end Katznelson.Substitutions
end
