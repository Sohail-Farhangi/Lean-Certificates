module
public import Katznelson.DialLayout

/-! The entire local address space has a cyclic generator and its order avoids all forbidden factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Dials
open Finset

open Switches
variable {I A : Type} {B : I → ℕ} {p q : Cell B → ℕ} {l : A → ℕ} {U : ℕ}
    [Fintype I] [Fintype A] [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] [∀ a, NeZero (l a)]
    (h : Separate l p q U)

include h

theorem Separate.all :
    IsAddCyclic ((∀ a, ZMod (l a)) × (∀ i, SetOfMasks p q i)) ∧
    Fresh ((∀ a, ZMod (l a)) × (∀ i, SetOfMasks p q i)) U := by
  refine ⟨AddGroup.isAddCyclic_prod_iff.mpr ⟨h.left.cyclic,
    cyclic_pi h.mask h.different,?_⟩,h.left.fresh.prod (Fresh.pi h.fresh)⟩
  rw [Nat.card_pi (β:=SetOfMasks p q)]
  apply Nat.Coprime.prod_right
  intro i _
  unfold SetOfMasks Masks
  rw [Nat.card_prod]
  exact (h.left.separate (h.big.slots i) (fun _ _ => (h.hi _ _).ne)).mul_right
    (h.left.separate (h.small.slots i) (fun _ _ => (h.lo _ _).ne'))

end Katznelson.Dials
end
