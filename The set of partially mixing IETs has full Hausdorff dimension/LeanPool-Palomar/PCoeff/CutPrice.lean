module

public import PCoeff.CutStep

/-! # The exact price of a cut for arbitrary return data -/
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


theorem price_step (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (f : Fin k → ℝ) (s : ℝ) :
    value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ f) s - value q y z f s =
      |z e.winner| * (rim p x (e.matrix ℝ *ᵥ f) s - rim q y f s -
        share (good q y f s) (reflectedCut q e y |s|)) := by
  have hy := (he.width_iff.mp hw).1
  have h : share (good p x (e.matrix ℝ *ᵥ f) s) (reflectedCut q e y |s|) =
      share (good q y f s) (reflectedCut q e y |s|) :=
    Mosaic.share_congr fun _ ht ↦ good_step he hp hw (lose_base (he.valid hp) hy _ _ ht.1)
  rw [single_change he hp hw z f s hz,cut_share he hp hw,h,rim_step he hp hw,
    add_sub_cancel_left]

end RankBand

end PMix.Fixed
