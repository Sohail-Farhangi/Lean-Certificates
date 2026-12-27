module
public import Revision.XAMulti
public import Mathlib.Algebra.Group.ForwardDiff

/-! Differentiate a two-parameter function in either order; restrict the argument by a homomorphism. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem walk_pre (L : A →+ B) (p : B → C) (t : List A) :
    walk t (p ∘ L) = walk (t.map L) p ∘ L := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,walk_cons,walk_cons,ih]
    ext
    simp [inc_def]

theorem walk_sub (t : List A) (p q : A → B) :
    walk t (p-q) = walk t p - walk t q := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [walk_cons,ih]
    ext
    simp only [inc_def,Pi.sub_apply]
    abel

theorem walk_switch (t : List A) (s : List B) (f : A → B → C) (x : A) (y : B) :
    walk t (fun a => walk s (f a) y) x = walk s (fun b => walk t (fun a => f a b) x) y := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [walk_cons,inc_def,ih]
    exact (congrFun (walk_sub s (fun b => walk t (fun a => f a b) (x+a))
      (fun b => walk t (fun a => f a b) x)) y).symm

theorem walk_same (a : A) (d : ℕ) (p : A → B) :
    walk (List.replicate d a) p = (fwdDiff a)^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ,walk_cons,ih,Function.iterate_succ_apply']; rfl


end Katznelson.Additive
end
