module

public import PCoeff.MistAmount
public import PCoeff.MistCommon

/-! # Exact correction at each backward step of a primitive period -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}


def cutPrice (r : Rows (Fin k)) (e : Arrow (Fin k)) (Y z : Fin k → ℝ) (d : ℝ) (G : Set ℝ) :=
  |z e.winner| * headMass G (r.losing e.side) Y e.loser (d-Y e.winner)

theorem correct (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w) (hz : e.matrix ℝ *ᵥ z ∈ cone p) :
    value p x (e.matrix ℝ *ᵥ z) (pole (e::l) w) (-d) +
      cutPrice r e Y z d (good r Y (pole l w) (-d)) =
    value r Y z (pole l w) (-d) := by
  have hm := (copies he h hp hf hs hw hj hd hl).amount he hp hs (meas_good ..)
  rw [same_prefix he hp hs,step_pole] at hm
  rw [step_pole,cutPrice]
  have ht := single_change he hp hs z (pole l w) (-d) hz
  rw [← hm] at ht
  linarith only [ht]

end Strand

end Hinge

end Prism
end PMix.Fixed
