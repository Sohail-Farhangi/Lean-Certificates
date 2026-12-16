module
public import Katznelson.ExampleTable
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort

/-! The printed stage order: the finite set of distinct admissible prefixes is sorted by lexicographic order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

variable (S : Set Profile)

def entries (m : ℕ) : Set (Lex (Word m)) := {w | ofLex w ∈ words S m}

def plain (m : ℕ) : entries S m ≃ words S m where
  toFun w := ⟨ofLex w.val,w.property⟩
  invFun w := ⟨toLex w.val,w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def countAt (m : ℕ) := Nat.card (words S m)

theorem many (hn : S.Nonempty) (m : ℕ) : 0 < countAt S m := by
  have : Nonempty (words S m) := (hn.image _).to_subtype
  exact Nat.card_pos

def ordered (m : ℕ) : Fin (countAt S m) ≃o entries S m := by
  classical
  letI := Fintype.ofFinite (entries S m)
  exact Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans
    (Nat.card_congr (plain S m)))

def enumerate (m : ℕ) : Fin (countAt S m) ≃ words S m :=
  (ordered S m).toEquiv.trans (plain S m)

theorem lexicographic (m : ℕ) {i j : Fin (countAt S m)} (hij : i < j) :
    toLex (enumerate S m i).val < toLex (enumerate S m j).val :=
  (ordered S m).strictMono hij

end Katznelson.Examples
end
