module
public import Katznelson.DialStrip

/-! Restrictions to one channel and coprimality between distinct channel products. -/
@[expose] public section
noncomputable section
namespace Katznelson.Dials
open Finset

open Switches
variable {I A : Type} {B : I → ℕ} {p q : Cell B → ℕ} {l : A → ℕ} {U : ℕ}

abbrev slots (p : Cell B → ℕ) (i : I) := fun b : Fin (B i) => p ⟨i,b⟩

abbrev SetOfMasks (p q : Cell B → ℕ) (i : I) := Masks (slots p i) (slots q i)

structure Separate (l : A → ℕ) (p q : Cell B → ℕ) (U : ℕ) : Prop where
  left : Strip l U
  big : Strip p U
  small : Strip q U
  lo : ∀ i j, q i < l j
  hi : ∀ i j, l i < p j
  gap : ∀ i j, q i < p j

theorem Strip.slots (h : Strip p U) (i : I) : Strip (Dials.slots p i) U :=
  h.along (fun b => ⟨i,b⟩) (fun _ _ he => by cases he; rfl)

variable [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] (h : Separate l p q U)
include h

theorem Separate.split (i j : I) :
    Nat.Coprime (Nat.card (Ringlets (slots p i))) (Nat.card (Ringlets (slots q j))) :=
  (h.big.slots i).separate (h.small.slots j) (fun _ _ => (h.gap _ _).ne')

theorem Separate.mask (i : I) : IsAddCyclic (SetOfMasks p q i) :=
  AddGroup.isAddCyclic_prod_iff.mpr
    ⟨(h.big.slots i).cyclic,(h.small.slots i).cyclic,h.split i i⟩

theorem Separate.fresh (i : I) : Fresh (SetOfMasks p q i) U :=
  (h.big.slots i).fresh.prod (h.small.slots i).fresh

theorem Separate.different (i j : I) (hij : i ≠ j) :
    (Nat.card (SetOfMasks p q i)).Coprime (Nat.card (SetOfMasks p q j)) := by
  have hd (a : Fin (B i)) (b : Fin (B j)) : (⟨i,a⟩ : Cell B) ≠ ⟨j,b⟩ :=
    fun he => hij (congrArg Sigma.fst he)
  unfold SetOfMasks Masks
  rw [Nat.card_prod,Nat.card_prod]
  exact ((h.big.slots i).separate (h.big.slots j) (fun a b => h.big.inj.ne (hd a b))
    |>.mul_right (h.split i j)).mul_left
    ((h.split j i).symm.mul_right ((h.small.slots i).separate (h.small.slots j)
      (fun a b => h.small.inj.ne (hd a b))))

end Katznelson.Dials
end
