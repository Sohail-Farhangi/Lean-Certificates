module
public import Katznelson.RouteSlide

/-! Oriented mask motions: gates outside the moving channel are fixed, including the dummy gate for the opposite answer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} {P : Plan S} {A : Fleet}

def Tilt (A : Fleet) {i t : ℕ} (hi : i ≤ t) (b : Fin (q i)) (e : ℤ)
    (x : (A t).C.X) (y z : (A t).C.MasksAt) : Prop :=
  (e = 1 ∧ SlideAt A hi b x y z) ∨ (e = -1 ∧ SlideAt A hi b x z y)

namespace Tilt
variable {i t : ℕ} {hi : i ≤ t} {b : Fin (q i)} {e : ℤ} {x : (A t).C.X}
    {y z : (A t).C.MasksAt} (d : Tilt A hi b e x y z)
include d

theorem stable {a : Bool} {u : ℕ} (hu : u ≠ i ∨ P.atRank t (ask i) = a) (j : ℕ) :
    door P A t x z a u j = door P A t x y a u j := by
  by_cases he : u = i
  · subst u
    simp [door,hu.resolve_left (not_not.mpr rfl)]
  have hs (v : u ≤ t) : slot v ≠ slot hi := fun h => he (congrArg Fin.val h)
  unfold door
  split
  · next h =>
    rcases d with ⟨_,h'⟩ | ⟨_,h'⟩ <;> rw [h'.still _ (hs h)]
  rfl

theorem lateral {a : Bool} (ha : P.atRank t (ask i) ≠ a) {j : ℕ}
    (hj : j < q i) (he : j ≠ b.val) :
    Close (Palette.tolerance i j (t-i))
      (door P A t x z a i j) (door P A t x y a i j) := by
  have hn : (⟨j,hj⟩ : Fin (q i)) ≠ b := fun e => he (congrArg Fin.val e)
  have hp := ((A t).C.pos.trans_le (A t).C.le).le
  have hδ := (A t).C.precision.trans ((fine t).2.2 i hi j hj)
  simp only [door,dite_eq_left hi,dite_eq_left hj,ite_eq_right ha]
  rcases d with ⟨_,h⟩|⟨_,h⟩
  · exact h.action.lateral hp hδ _ hn
  exact close_sym (h.action.lateral hp hδ _ hn)

theorem moving {a : Bool} (ha : P.atRank t (ask i) ≠ a) :
    Close (Palette.tolerance i b.val (t-i))
      (door P A t x z a i b.val) (rotated (t-i) e (door P A t x y a i b.val)) := by
  have hp := ((A t).C.pos.trans_le (A t).C.le).le
  have hδ := (le_max_right _ _).trans_lt
    ((A t).C.precision.trans ((fine t).2.2 i hi b.val b.isLt))
  simp only [door,dite_eq_left hi,dite_eq_left b.isLt,ite_eq_right ha]
  rcases d with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact h.action.turn hp hδ
  exact return_turn (h.action.turn hp hδ)

theorem safe {a : Bool} (ha : P.atRank t (ask i) ≠ a)
    (hf : (door P A t x y a i b.val).1 ≠ full) :
    (A t).C.P x z = (A t).C.P x y ∧
    (A t).C.bad x z = false ∧ (A t).C.bad x y = false := by
  simp only [door,dite_eq_left hi,dite_eq_left b.isLt,ite_eq_right ha] at hf
  rcases d with ⟨_,h⟩|⟨_,h⟩
  · exact h.guarded _ (.inl hf)
  obtain ⟨e,h₁,h₂⟩ := h.guarded (A t).C.E (.inr hf)
  exact ⟨e.symm,h₂,h₁⟩

end Tilt

end Katznelson.Routing
end
