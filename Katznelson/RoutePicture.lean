module
public import Katznelson.RouteView

/-! Finite names with an explicit backward sum for each mask. Only higher structural digits and higher randomizing digits can affect a given mask. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

def spill (s : ℕ) (v : Prior A s) : Masks A :=
  fun t => if ht : t < s then v ⟨t,ht⟩ else 0

def current (h : Ready A) (z : Digits) (t : ℕ) := (h.dial t).read (z.x t)

def tops (h : Ready A) (z : Digits) : Tops A :=
  fun t => (current h z t).1

def pour (s : ℕ) : Masks A :=
  spill s (current h z s).2 + spill s (F.noise s (z.d s)).earlier

def masks : Masks A := ∑ s ∈ range n, F.pour h z s

def view := scene P A z.w (tops h z) (F.masks h n z)

def canvas : Canvas where
  cut a := F.cut P n (F.deck.digits A a)
  view a := F.view P h n (F.deck.digits A a)
  carry a := stamps P A F.deck n (F.deck.digits A a)

def digits (a : ℤ) (t : ℕ) : Fin (V t) :=
  ⟨((F.deck.digits A a).w t).toNat,by
    have hv := v_pos t
    exact (show ((a / (F.deck.D A t:ℤ)) % V t).toNat < V t by
      have := Int.emod_lt_of_pos (a / (F.deck.D A t:ℤ)) (show 0 < (V t:ℤ) by omega)
      omega)⟩

def print : Limit.Print V where
  pic := F.canvas P h n
  low := F.digits
  rep a i := Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := v_pos i; omega))

end Layout

namespace Hop
variable {P} (r : Hop P A)

def delta : Masks A :=
  Layout.spill r.l r.dst.2 - Layout.spill r.l r.src.2

theorem delta_eq (t : ℕ) :
    r.delta t = extend P A r.w t - extend P A r.v t := by
  by_cases ht : t < r.l
  · simp only [delta,Pi.sub_apply,Layout.spill,dite_eq_left ht]
    rfl
  have hn : ¬enabled P r.n r.i t := fun h => ht (h.1.trans_le (Nat.le_add_right ..))
  simp only [delta,Pi.sub_apply,Layout.spill,dite_eq_right ht,extend_zero _ _ hn]

end Hop

namespace Layout

end Layout

end Katznelson.Routing
end
