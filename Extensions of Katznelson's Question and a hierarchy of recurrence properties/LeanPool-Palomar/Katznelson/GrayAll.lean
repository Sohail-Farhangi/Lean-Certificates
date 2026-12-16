module
public import Katznelson.GrayMore

/-! Uniform carry-tag order with one possible coordinate change per step, for any finite index set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

def Order.transport {I J : Type} (d : Order I) (e : I ≃ J) : Order J where
  n := d.n
  pos := d.pos
  R := d.R
  read := d.read.trans ((e.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  wrap := by
    intro a b ha hb
    exact congrArg (e.arrowCongr (Equiv.refl _)) (d.wrap a b ha hb)
  step := by
    intro a b h i j hi hj
    exact e.symm.injective (d.step a b h _ _ hi hj)

def emptyOrder : Order PEmpty where
  n := 1
  pos := by decide
  R := Unit
  read := { toFun := fun _ => (0,())
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := by
              intro u
              exact Prod.ext (funext fun i => i.elim) (Subsingleton.elim _ _) }
  wrap := fun _ _ _ _ => funext fun i => i.elim
  step := by intro _ _ _ i; exact i.elim

theorem construct (I : Type) [Fintype I] : Nonempty (Order I) := by
  exact Fintype.induction_empty_option (P:=fun T _ => Nonempty (Order T))
    (fun _ _ _ e h => ⟨h.some.transport e⟩) ⟨emptyOrder⟩
    (fun _ _ h => ⟨h.some.more⟩) I

def key := Classical.choice (construct (Zone × Slot))

def address : Fin key.n ≃ Tags × key.R :=
  key.read.trans ((Equiv.curry Zone Slot (ZMod 11)).prodCongr (Equiv.refl _))

theorem ends (a b : Fin key.n) (ha : a.val+1=key.n) (hb : b.val=0) :
    (address a).1 = (address b).1 :=
  congrArg (Equiv.curry Zone Slot (ZMod 11)) (key.wrap _ _ ha hb)

theorem jump (a b : Fin key.n) (h : a.val+1 = b.val) (z : Zone) :
    (ink ((address b).1 z - (address a).1 z)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_ink, Pi.sub_apply, sub_ne_zero] at hi hj
  exact congrArg Prod.snd (key.step a b h (z,i) (z,j) hi.symm hj.symm)

end Katznelson.Gray
end
