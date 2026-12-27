module
public import Revision.XKCore

/-! Finite-difference degree on arbitrary abelian groups; zero is the bound for constant functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

def shift (a : A) (p : A → B) : A → B := fun x => p (x+a)
def inc (a : A) (p : A → B) : A → B := shift a p - p
def Fits : ℕ → (A → B) → Prop
  | 0,p => ∀ a, inc a p = 0
  | d+1,p => ∀ a, Fits d (inc a p)

theorem inc_def (a : A) (p : A → B) (x : A) : inc a p x = p (x+a) - p x := rfl
omit [AddCommGroup B] in
theorem shift_zero (p : A → B) : shift 0 p = p := by ext; simp [shift]
omit [AddCommGroup B] in
theorem shift_shift (a b : A) (p : A → B) : shift a (shift b p) = shift (a+b) p := by
  ext; simp [shift,add_assoc]
theorem inc_swap (a b : A) (p : A → B) :
    inc a (inc b p) = inc b (inc a p) := by
  ext
  simp only [inc_def,add_assoc,add_comm a b]
  abel
theorem fits_zero : Fits 0 p ↔ ∀ x, p x = p 0 := by
  rw [Fits]
  constructor
  · intro h x
    simpa [inc_def,sub_eq_zero] using congrFun (h x) 0
  intro h a
  funext x
  rw [inc_def,h (x+a),h x,sub_self]
  rfl


end Katznelson.Additive
end
