module
public import Revision.XADegree

/-! Basic operations on discrete polynomial maps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem Fits.add (hp : Fits d p) (hq : Fits d q) : Fits d (p+q) := by
  induction d generalizing p q with
  | zero =>
    rw [fits_zero] at *
    intro x
    simp only [Pi.add_apply,hp x,hq x]
  | succ d ih =>
    rw [Fits] at *
    intro a
    rw [show inc a (p+q) = inc a p + inc a q by ext; simp [inc_def]; abel]
    exact ih (hp a) (hq a)

theorem Fits.map (hp : Fits d p) (L : B →+ C) : Fits d (L ∘ p) := by
  induction d generalizing p with
  | zero => exact fits_zero.mpr fun x => congrArg L (fits_zero.mp hp x)
  | succ d ih =>
    rw [Fits] at *
    intro a
    rw [show inc a (L ∘ p) = L ∘ inc a p by ext; simp [inc_def]]
    exact ih (hp a)

theorem Fits.succ (hp : Fits d p) : Fits (d+1) p := by
  induction d generalizing p with
  | zero =>
    rw [Fits] at hp
    rw [Fits]
    intro a
    rw [hp]
    exact fits_zero.mpr fun _ => rfl
  | succ d ih =>
    rw [Fits] at hp
    rw [Fits]
    exact fun a => ih (hp a)

theorem Fits.raise (hp : Fits d p) {k : ℕ} (h : d ≤ k) : Fits k p := by
  induction h with
  | refl => exact hp
  | step h ih => exact ih.succ


end Katznelson.Additive
end
