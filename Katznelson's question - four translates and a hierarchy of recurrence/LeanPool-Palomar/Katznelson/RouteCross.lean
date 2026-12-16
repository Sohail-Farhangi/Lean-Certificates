module
public import Katznelson.RouteBumper
public import Katznelson.RoutePair

/-! The horizontal part of a record. Both orientations satisfy the same gate estimate and the same sign test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

abbrev Edge (A : Fleet) (x y : Tops A) (t : ℕ) :=
  (A t).C.G (x t) (y t) ∨ (A t).C.G (y t) (x t)

variable {x y : Tops A} {t : ℕ}

theorem reverse (u : Masks A) (he : Edge A x y t)
    (hg : (A t).C.bad (x t) (u t) ≠ true ∨ (A t).C.bad (y t) (u t) ≠ true) :
    dist ((A t).C.P (y t) (u t)) (-(A t).C.P (x t) (u t)) < 1 := by
  apply lt_trans _ ((fine t).2.1.trans (by norm_num : (1:ℝ)/4 < 1))
  exact he.elim (fun h => (A t).C.high h _ hg) (fun h => (A t).C.high_rev h _ hg)

theorem pass (P : Plan S) (u : Masks A) (he : Edge A x y t ∨ y t = x t)
    (a : Bool) (i j : ℕ) (hi : i ≤ t) (hj : j < q i) :
    Close (Palette.tolerance i j (t-i))
      (door P A t (y t) (u t) a i j) (door P A t (x t) (u t) a i j) := by
  left
  apply lt_trans _ ((fine t).2.2 i hi j hj)
  simp only [door,dite_eq_left hi,dite_eq_left hj]
  split
  · rw [dist_self]; exact (fine t).1
  rcases he with (h|h)|h
  · exact (A t).C.horizontal h _ _ _
  · rw [dist_comm]; exact (A t).C.horizontal h _ _ _
  rw [h,dist_self]
  exact (fine t).1

end Katznelson.Routing
end
