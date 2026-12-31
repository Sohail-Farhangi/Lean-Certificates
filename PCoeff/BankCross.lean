module

public import PCoeff.BankPurse

/-! # Paying for a crossing of the wide-column cutoff -/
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

theorem narrow (hw : x e.winner ≤ D) :
    purse D T y g = purse D T x h := by
  have hl := hx.2.1.le.trans hw
  have hn := (sub_le_self _ (hx.1 e.loser).le).trans hw
  apply sub_eq_zero.mp
  rw [moved he hx hg]
  simp [coin,not_lt.mpr hn,not_lt.mpr hl,not_lt.mpr hw]

theorem crossed (hd : 0 < D) (hs : Safe D T x h)
    (hw : D < x e.winner) (hh : y e.winner ≤ D) :
    cap k D T ≤ purse D T y g - purse D T x h := by
  rw [moved he hx hg]
  rw [hx.2.2.1] at hh
  have hl := hs.1 e.winner
  have ht := hs.2 _ hw
  have hK : 0 ≤ room k D := by unfold room; positivity
  have hδ : cap k D T = (room k D - D)*T := by unfold cap room; ring
  rw [hδ]
  simp only [coin,ite_eq_right (not_lt.mpr hh),ite_eq_left hw]
  split
  next hb =>
    linarith only [mul_le_mul_of_nonneg_right ht hK,
      mul_le_mul_of_nonneg_left ht hd.le, mul_le_mul_of_nonneg_right hh hl.le,
      mul_nonneg hK hl.le]
  next hb =>
    have hh' : x e.winner - D ≤ D := by linarith only [hh,not_lt.mp hb]
    have hu := (mul_le_mul_of_nonneg_right hh' hl.le).trans
      (mul_le_mul_of_nonneg_left ht hd.le)
    linarith only [hu,mul_le_mul_of_nonneg_right ht hK]

end Bank

end Traverse
end PMix.Fixed
