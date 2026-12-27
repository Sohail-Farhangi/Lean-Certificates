module
public import Revision.XDOperate

/-! Expanding commuting directional derivatives by assignments of input to output slots. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J L A : Type} [CommRing A]

variable [Fintype I] [Fintype L] [DecidableEq I]

theorem expand_dir (v : I → L → A) (p : MvPolynomial L A) (x : L → A) :
    eval x ((∏ i, directOp (v i)).val p) =
      ∑ a : I → L, (∏ i, v i (a i)) * eval x ((∏ i, diffOp A (a i)).val p) := by
  classical
  unfold directOp
  rw [Fintype.prod_sum,op_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : (∏ i, v i (a i) • diffOp A (a i)) =
      (∏ i, v i (a i)) • ∏ i, diffOp A (a i) := by
    simp only [Algebra.smul_def,Finset.prod_mul_distrib,map_prod]
  rw [he,op_smul,Algebra.smul_def,algebraMap_eq,map_mul,eval_C]


end Katznelson.Substitutions
end
