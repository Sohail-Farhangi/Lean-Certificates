module
public import Revision.XAWalk

/-! Vanishing of an entire order is equivalent to the recursive degree inequality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem fits_iff : Fits d p ↔ ∀ t : List A, t.length = d+1 → walk t p = 0 := by
  induction d generalizing p with
  | zero =>
    rw [Fits]
    constructor
    · intro h t e
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
      exact h a
    intro h a
    exact h [a] rfl
  | succ d ih =>
    rw [Fits]
    constructor
    · intro h t e
      cases t with
      | nil => simp at e
      | cons a t => exact ih.mp (h a) t (Nat.succ.inj e)
    intro h a
    exact ih.mpr fun t e => h (a::t) (congrArg Nat.succ e)

theorem top_const (hp : Fits d p) (t : List A) (e : t.length = d) :
    walk t p = fun _ => walk t p 0 := by
  have h : Fits (0 + t.length) p := by simpa [e] using hp
  exact funext (fits_zero.mp (Fits.reduce t h))

theorem inc_nsmul (h : Fits 1 p) (a : A) (m : ℕ) :
    inc (m • a) p = m • inc a p := by
  have hv (x : A) : inc a p x = inc a p 0 := fits_zero.mp (h a) x
  induction m with
  | zero => simp [inc,shift_zero]
  | succ m ih =>
    rw [succ_nsmul,succ_nsmul,← ih]
    funext x
    have e := (hv (x + m • a)).trans (hv x).symm
    rw [Pi.add_apply,← e]
    simp only [inc_def,← add_assoc]
    abel


end Katznelson.Additive
end
