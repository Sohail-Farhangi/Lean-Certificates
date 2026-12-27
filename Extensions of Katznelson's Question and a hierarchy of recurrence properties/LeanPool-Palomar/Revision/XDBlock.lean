module
public import Revision.XDOneFactor

/-! One derivative per separate block acts factor by factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

variable [Fintype I] [DecidableEq I]
theorem diff_blocks (k : I → L) (a : I → MvPolynomial L A)
    (hd : ∀ i j, j ≠ i → pderiv (k i) (a j) = 0) (D : Finset I) :
    (∏ i ∈ D, diffOp A (k i)).val (∏ j, a j) =
      ∏ j, if j ∈ D then pderiv (k j) (a j) else a j := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [Finset.prod_insert hi,op_mul,ih,diff_apply,diff_prod_single _ _ i]
    · refine Finset.prod_congr rfl ?_
      intro j _
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]
    intro j h
    by_cases e : j ∈ D
    · rw [ite_eq_left e,pderiv_comm,hd i j h,map_zero]
    rw [ite_eq_right e,hd i j h]


end Katznelson.Substitutions
end
