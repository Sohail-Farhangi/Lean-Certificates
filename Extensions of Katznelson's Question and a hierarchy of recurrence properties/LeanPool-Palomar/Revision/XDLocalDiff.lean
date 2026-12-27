module
public import Revision.XDByParts
public import Revision.XDLocal

/-! The first two directional coefficients of an independent block. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

theorem eval_local_diff (i : I) (w : ℕ) (q f : R) (s : Bool) :
    eval (point I f) (pderiv (i,s) (localForm i w q)) = atX i (front w q f s) := by
  classical
  rw [localForm,pderiv_mul,pderiv_pow,partial_local]
  cases s <;> simp [point,takeD,front,atX,map_evalQ,Polynomial.aeval_comp]


end Katznelson.Substitutions
end
