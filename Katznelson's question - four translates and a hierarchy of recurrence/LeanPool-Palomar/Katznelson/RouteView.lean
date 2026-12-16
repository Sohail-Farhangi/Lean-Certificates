module
public import Katznelson.RouteDouble

/-! A finite picture separates high columns, masks and low values. Dummy channels are shut gates. All non-geometric inputs come from the stationary randomizing digits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette

variable {S : Set Profile} (P : Plan S) (A : Fleet)
abbrev Tops := ∀ t, (A t).C.X
abbrev Masks := ∀ t, (A t).C.MasksAt

def door (t : ℕ) (x : (A t).C.X) (y : (A t).C.MasksAt)
    (a : Bool) (i j : ℕ) : Gate :=
  if hi : i ≤ t then
    if hj : j < q i then
      if P.atRank t (ask i) = a then (shut,1)
      else port ((A t).C.board x y (slot hi)) ⟨j,hj⟩
    else (shut,1)
  else (shut,1)

def scene (w : ℕ → ℤ) (x : Tops A) (y : Masks A) : View where
  gate a i j u := door P A (i+u) (x (i+u)) (y (i+u)) a i j
  P t := (A t).C.P (x t) (y t)
  bad t := (A t).C.bad (x t) (y t)
  w := w

structure Noise (t : ℕ) where
  earlier : Prior A t
  code : Reading.Code
  c : Bool → Spin
  g : Bool → Spin
  h : Bool → ℕ → ℕ → Spin

structure Layout where
  deck : Deck
  noise : ∀ t, ℤ → Noise A t

variable {A}

namespace Layout
variable (F : Layout A) (n : ℕ) (z : Digits)

def atDigit (t : ℕ) := F.noise t (if t < n then z.d t else 0)

def cut : Cut where
  n := n
  B := q
  k := ask
  ρ := P.answer
  p := P.atRank
  fallback := P.p 0
  h a i j u := (F.atDigit n z (i+u)).h a i j
  g a i := (F.atDigit n z i).g a
  c a i := (F.atDigit n z i).c a
  z i := (F.atDigit n z i).code

theorem cut_eq {z z' : Digits} (hd : ∀ t < n, z'.d t = z.d t) :
    F.cut P n z' = F.cut P n z := by
  have he : F.atDigit n z' = F.atDigit n z := by
    funext t
    by_cases h : t < n
    · simp [atDigit,h,hd t h]
    simp [atDigit,h]
  unfold cut
  rw [he]

end Layout

end Katznelson.Routing
end
