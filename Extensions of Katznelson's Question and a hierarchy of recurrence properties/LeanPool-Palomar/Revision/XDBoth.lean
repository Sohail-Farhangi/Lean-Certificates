module
public import Revision.XDMove
public import Revision.XDAttached

/-! Both sides of the integration-by-parts identity as sums of individual rows. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I] [Fintype E]
theorem attached_all (f : R) (w : I → ℕ) (q : E → I → R) (r : Rows I) :
    attached f (fullForm w q) (assignRow r) =
      rename r.1 (∑ e, firstRow (w ∘ r.1) (q e ∘ r.1) f r.2) := by
  have e : attached f (fullForm w q) (assignRow r) =
      ∑ i, attached f (whole w (q i)) (assignRow r) := by
    simp only [attached,fullForm,map_sum]
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun _ _ => attached_whole _ _ _ _

theorem matrix_all (f : R) (w : I → ℕ) (q : E → I → R) (r : Rows I) :
    matrix w q f r = ∑ e, lateRow (w ∘ r.1) (q e ∘ r.1) f r.2 := by
  simp only [matrix,atJets,symbols,lateRow,purePoly,atX,eval_shifted,Function.comp_apply]

theorem move_all [DecidableEq I] [Nonempty I] (w : I → ℕ) (q : E → I → R) (K : M I) (f : R) :
    ∑ s, parts s (K * ∑ e, lateRow w (q e) f s) =
      ∑ s, parts s K * ∑ e, firstRow w (q e) f s := by
  simp only [Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => kernel_move _ _ _ _


end Katznelson.Substitutions
end
