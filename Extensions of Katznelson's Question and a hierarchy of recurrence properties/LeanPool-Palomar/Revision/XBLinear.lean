module
public import Revision.XBRemove
public import Revision.XBTower

/-! Finite-degree polynomials vanishing at zero factor additively through a finite stack of symmetric tensors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {B : Type} [AddCommGroup B] {p : R → B} {d : ℕ}

theorem linearize (hp : Fits d p) (h0 : p 0 = 0) :
    ∃ L : Stack d →+ B, ∀ q, L (stack d q) = p q := by
  induction d generalizing p with
  | zero =>
    refine ⟨0,fun q => ?_⟩
    rw [fits_zero.mp hp q,h0]
    rfl
  | succ d ih =>
    obtain ⟨L,hL⟩ := pull_top hp
    obtain ⟨M,hM⟩ := ih hL (by simp [h0,tp_zero])
    refine ⟨M.comp (truncate d) + L.comp (terminal d),?_⟩
    intro q
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,truncate_stack,
      terminal_stack,hM,Pi.sub_apply,Function.comp_apply,sub_add_cancel]


end Katznelson.Additive
end
