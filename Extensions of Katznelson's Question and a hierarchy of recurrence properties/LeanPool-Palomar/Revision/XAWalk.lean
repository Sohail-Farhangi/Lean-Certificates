module
public import Revision.XADegree

/-! Iterated differences and the drop of degree after removing directions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

def walk : List A → (A → B) → A → B
  | [],p => p
  | a::t,p => walk t (inc a p)

theorem walk_inc (a : A) (t : List A) (p : A → B) :
    walk t (inc a p) = inc a (walk t p) := by
  induction t generalizing p with
  | nil => rfl
  | cons b t ih => rw [walk,walk,inc_swap,ih]

theorem walk_cons (a : A) (t : List A) (p : A → B) :
    walk (a::t) p = inc a (walk t p) := walk_inc a t p

theorem walk_map (t : List A) (L : B →+ C) (p : A → B) :
    walk t (L ∘ p) = L ∘ walk t p := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [walk_cons,walk_cons,ih]
    ext
    simp [inc_def]

theorem Fits.reduce (t : List A) (h : Fits (d+t.length) p) : Fits d (walk t p) := by
  induction t generalizing p with
  | nil => exact h
  | cons a t ih =>
    rw [List.length_cons,← Nat.add_assoc,Fits] at h
    exact ih (h a)


end Katznelson.Additive
end
