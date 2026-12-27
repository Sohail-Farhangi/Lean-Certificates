module
public import Revision.XDSimultaneous

/-! The tuple of strictly positive tensor powers, with no order-zero coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {B : Type} [AddCommGroup B] {p : R → B} {d : ℕ}

abbrev Stack (d : ℕ) := (k : Fin d) → M (Fin (k.val+1))

def stack (d : ℕ) (q : R) : Stack d := fun k => tensorPower (Fin (k.val+1)) q

def truncate (d : ℕ) : Stack (d+1) →+ Stack d where
  toFun u k := u k.castSucc
  map_zero' := rfl
  map_add' _ _ := rfl

def terminal (d : ℕ) : Stack (d+1) →+ M (Fin (d+1)) where
  toFun u := u (Fin.last d)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem tp_zero (d : ℕ) : tensorPower (Fin (d+1)) 0 = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1)))
  exact map_zero _

theorem truncate_stack (q : R) (d : ℕ) : truncate d (stack (d+1) q) = stack d q := rfl
theorem terminal_stack (q : R) (d : ℕ) :
    terminal d (stack (d+1) q) = tensorPower (Fin (d+1)) q := rfl


end Katznelson.Additive
end
