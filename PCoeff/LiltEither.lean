module

public import PCoeff.LiltTwo
public import PCoeff.SpindleMirror
public import PCoeff.RayFace

/-! # The same two-head inequality on the opposite row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


open Shape Gate

theorem Fund.flip (hf : Fund p x) (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    Fund (turn p) x := by
  intro e he v
  have h := hf (-e) (by rwa [abs_neg]) v
  rw [rim_both hp hx,abs_neg] at h
  have hs := Mirror.matched hp hx v (-e)
  rw [neg_neg] at hs
  rw [rim,hs]
  exact h

theorem either {β : Bool} (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1) (hz' : 0 ≤ height q (undo l z) i)
    (hf : Fund p x) (hi : (face β q).jump y i = -g) (hg : 0 < g) (hb : 4*g ≤ y i)
    (hs : 4*|s| ≤ y i) (hj : L (face β q) y j + y j = L (face β q) y i)
    (he : |(|s| - n*g)| ≤ g/2)
    (hc : c ≤ |(|s| - n*g)|) (hu : c ≤ y j) (hv : c ≤ g-y j) (f : Fin k → ℝ) :
    y i*height q (undo l z) i*c ≤ 4*g*volumeLoss p x f s := by
  cases β
  · exact two h hp hw hx hz hz' hf hi hg hb hs hj he hc hu hv f
  have ht : height (turn q) (undo (l.map Mirror.change) (-z)) = height q (undo l z) := by
    rw [map_neg,Mirror.vertical,undo,Mirror.mat]
    rfl
  have hh := two (Mirror.walk h) (valid_turn hp) (Mirror.widths h hw) hx (z:=-z)
    (by rw [Mirror.vertical]; exact hz) (by rw [ht]; exact hz')
    (hf.flip hp hx.1) hi hg hb (s:=-s) (by rwa [abs_neg]) hj
    (n:=n) (by rwa [abs_neg]) (by rwa [abs_neg]) hu hv f
  rwa [ht,volumeLoss,Mirror.matched hp hx.1] at hh

end Lilt
end RankBand
end PMix.Fixed
