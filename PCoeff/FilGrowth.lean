module

public import PCoeff.FilBad

/-! # Paying for the whole increment in the clipped winner width -/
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

variable {m n : Fin k}

variable {R : ℝ}


theorem growth (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w) (hz : e.matrix ℝ *ᵥ z ∈ cone p)
    (ht : Y e.winner ≤ d) :
    |z e.winner| * min (Y e.loser) (d - Y e.winner) ≤
      height r z ⬝ᵥ Y - value p x (e.matrix ℝ *ᵥ z) (pole (e::l) w) (-d) := by
  have ht' := correct he h hp hf hs hw hj hd hl hz
  let G := good r Y (pole l w) (-d)
  have hy := (he.width_iff.mp hs).1
  have hh := head_deficit (A:=r.losing e.side) (sub_nonneg.mpr ht) (hy e.loser) G
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add le_rfl (bad_charge he hp hz Gᶜ Y)).trans ?_
  have hc := weight_compl (meas_good r Y (pole l w) (-d)) r hy z
  unfold cutPrice value at ht'
  unfold value G
  linarith only [ht',hc]

end Strand

end Hinge

end Prism
end PMix.Fixed
