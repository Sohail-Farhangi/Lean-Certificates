module
public import Revision.XDLocalDiff
public import Revision.XDPermute

/-! Identify the coefficient attached to a bijective assignment. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I]

theorem attached_whole (f : R) (w : I → ℕ) (v : I → R) (r : Rows I) :
    attached f (whole w v) (assignRow r) =
      rename r.1 (purePoly (fun i => front (w (r.1 i)) (v (r.1 i)) f (r.2 i))) := by
  classical
  let P (i : I) := localForm (r.1 i) (w (r.1 i)) (v (r.1 i))
  have he : whole w v = ∏ i, P i :=
    (Fintype.prod_equiv r.1 P (fun i => localForm i (w i) (v i)) (fun i => rfl)).symm
  have ho (i j : I) (h : j ≠ i) : pderiv (put (assignRow r) i) (P j) = 0 :=
    other_local _ _ (r.1.injective.ne h) _ _ _
  rw [attached,he,diff_blocks _ P ho,map_prod,purePoly,map_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [ite_eq_left (Finset.mem_univ i),on_atX,rename_X]
  exact eval_local_diff (r.1 i) _ _ f (r.2 i)


end Katznelson.Substitutions
end
