module

public import PCoeff.BankPurse

/-! # Balance when the winner stays wide -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


variable (he : e.winner ≠ e.loser) (hx : WidthStep e x y) (hg : g = h ᵥ* e.matrix ℝ)
include he hx hg

theorem refill (hw : D < y e.winner) (hl : D < x e.loser) :
    purse D T y g - purse D T x h = ((2*(k:ℝ)+1)*D)*h e.winner := by
  rw [moved he hx hg]
  rw [hx.2.2.1] at hw
  have hh := hw.trans_le (sub_le_self _ (hx.1 e.loser).le)
  simp only [coin,room,ite_eq_left hw,ite_eq_left hl,ite_eq_left hh]
  ring

theorem spend (hw : D < y e.winner) (hl : x e.loser ≤ D) :
    purse D T y g - purse D T x h = -(x e.loser * h e.winner) := by
  rw [moved he hx hg]
  rw [hx.2.2.1] at hw
  have hh := hw.trans_le (sub_le_self _ (hx.1 e.loser).le)
  simp only [coin,ite_eq_left hw,ite_eq_right (not_lt.mpr hl),ite_eq_left hh]
  ring

end Bank

end Traverse
end PMix.Fixed
