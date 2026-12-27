module
public import Revision.XIPinch

/-! The quotient of a difference by its input difference restricts to the derivative on the diagonal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]
theorem diagonal_derivative (b : Rest i) (f : R) :
    ∃ h : M I, plug f (wall i b.val) = wall i b.val * h ∧
      meetAt i b h = atX b (Polynomial.derivative f) := by
  obtain ⟨h,he⟩ := wall_preserve f i b.val
  refine ⟨h,he,?_⟩
  have ht := congrArg (fun p => meetAt i b (pderiv i p)) he
  rw [partial_plug,pderiv_mul,map_add,map_mul (meetAt i b) (wall _ _),meet_wall,zero_mul,
    add_zero] at ht
  have hd : pderiv i (wall i b.val) = 1 := by
    rw [wall,map_sub,pderiv_X_self,pderiv_X_of_ne b.property,sub_zero]
  rw [hd,map_one,one_mul,one_mul,meet_atX,pinch_i] at ht
  exact ht.symm


end Katznelson.Substitutions
end
