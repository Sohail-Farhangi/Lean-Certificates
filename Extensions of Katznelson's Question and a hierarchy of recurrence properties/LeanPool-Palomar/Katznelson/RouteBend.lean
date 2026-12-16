module
public import Katznelson.RouteTilt

/-! One vertical phase segment and its effect on the other answer. The case of an empty product is allowed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

structure Bend (r : Hop P A) (x : Tops A) (y z : Masks A)
    (b : Fin (q r.i)) (e : ℤ) : Prop where
  sign : e = 1 ∨ e = -1
  slide : ∀ t, ∀ ht : r.active t, Tilt A ht.2.1 b e (x t) (y t) (z t)
  rest : ∀ t, ¬r.active t → ∀ i j,
    door P A t (x t) (z t) r.a i j = door P A t (x t) (y t) r.a i j

variable {r : Hop P A} {x : Tops A} {y z : Masks A}

theorem bend (hd : z-y = r.delta) (x : Tops A) :
    ∃ b, Bend r x y z b 1 := by
  obtain ⟨b,hb⟩ := r.turn
  refine ⟨b,Or.inl rfl,fun t ht => .inl ⟨rfl,hb _ ht _ _ _ (congrFun hd t)⟩,?_⟩
  intro t ht i j
  have hs : z t = y t := sub_eq_zero.mp ((congrFun hd t).trans (r.out ht))
  rw [hs]

theorem braced {t : ℕ} {a : Bool} (ha : a ≠ r.a)
    (ht : r.active t) {b : Fin (q r.i)} {e : ℤ}
    (hs : Tilt A ht.2.1 b e (x t) (y t) (z t)) (i j : ℕ) :
    door P A t (x t) (z t) a i j = door P A t (x t) (y t) a i j := by
  have h₁ : P.atRank t (ask r.i) ≠ r.a := ht.2.2
  apply hs.stable _ j
  right
  revert h₁ ha
  cases a <;> cases r.a <;> cases P.atRank t (ask r.i) <;> simp

end Katznelson.Routing
end
