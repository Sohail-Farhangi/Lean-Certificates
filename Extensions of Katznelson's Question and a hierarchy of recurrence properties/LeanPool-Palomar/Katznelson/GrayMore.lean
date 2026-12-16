module
public import Katznelson.GrayLine

/-! Inductive step of the reflected enumeration. The old coordinates match exactly whenever the new coordinate advances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

namespace Order
variable {I : Type} (d : Order I)

def add : Fin (22*d.n) ≃ (Option I → ZMod 11) × (Bool × d.R) :=
  finProdFinEquiv.symm.trans (((fold.prodCongr d.read).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
      ((Equiv.piOptionEquivProd (β:=fun _ => ZMod 11)).symm.prodCongr (Equiv.refl _)))

def more : Order (Option I) where
  n := 22*d.n
  pos := Nat.mul_pos (by decide) d.pos
  R := Bool × d.R
  read := d.add
  wrap := by
    intro a b ha hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := corners ha hb
    funext j
    cases j with
    | none => exact fold_ends h₁ h₃
    | some i => exact congrFun (d.wrap _ _ h₂ h₄) i
  step := by
    intro a b h i j hi hj
    rcases Gray.next h with ⟨he,hs⟩|⟨_,ha,hb⟩
    · have h₀ : (d.add a).1 none = (d.add b).1 none :=
        congrArg (fun z => (fold z).1) he
      cases i with
      | none => contradiction
      | some i =>
        cases j with
        | none => contradiction
        | some j => exact congrArg some (d.step _ _ hs i j hi hj)
    have h₁ (k : I) : (d.add a).1 (some k) = (d.add b).1 (some k) :=
      congrFun (d.wrap _ _ ha hb) k
    cases i <;> cases j <;> first | rfl | exact (hi (h₁ _)).elim | exact (hj (h₁ _)).elim

end Order

end Katznelson.Gray
end
