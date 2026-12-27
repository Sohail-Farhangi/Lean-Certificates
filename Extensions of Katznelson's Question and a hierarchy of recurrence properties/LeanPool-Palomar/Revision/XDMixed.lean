module
public import Revision.XDPoint
public import Revision.XDDerive
public import Revision.XDExpansion

/-! All mixed affine derivatives in the allowed directions still belong to the prescribed subspace. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I]
theorem mixed_allowed (U : Submodule ℚ (M I)) (p : Form I)
    (h : ∀ f, Allowed g f → eval (point I f) p ∈ U) (v : I → R) (hv : ∀ i, g ∣ v i)
    (D : Finset I) (f : R) (hf : Allowed g f) :
    eval (point I f) ((∏ i ∈ D, directOp (point I (v i))).val p) ∈ U := by
  classical
  induction D using Finset.induction_on generalizing f with
  | empty => rw [Finset.prod_empty,op_one]; exact h f hf
  | @insert i D hi ih =>
    rw [prod_insert hi,op_mul]
    apply direct_mem
    intro t
    have ha : Allowed g (f + t • v i) := by
      unfold Allowed
      rw [add_sub_right_comm,Algebra.smul_def]
      exact dvd_add hf (dvd_mul_of_dvd_right (hv i) _)
    rw [show (fun a => point I f a + point I (v i) a * algebraMap ℚ (M I) t) =
      point I (f + t • v i) from funext fun a => (point_add _ _ _ a).symm]
    exact ih _ ha


end Katznelson.Substitutions
end
