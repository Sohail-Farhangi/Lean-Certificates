module

public import PCoeff.CutPayer

/-! # Off-peak control even in the presence of narrow winners -/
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


def Reduced (p : Rows (Fin k)) (x z : Fin k → ℝ) (d u : ℝ)
    (i j : Fin k) (a b : ℝ) :=
  (∀ o, o ≠ i → min (Suspend.up p z o) a * min (x o) d ≤ u) ∧
  (∀ o, o ≠ j → min (dn p z o) b * min (x o) d ≤ u)

theorem reduce (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Caps q z (a+b))
    (hi : |s| ≤ y i) (hj : |s| ≤ y j) (hi' : a ≤ Suspend.up q z i) (hj' : b ≤ dn q z j)
    (hg : rim p x (product ℝ l *ᵥ f) s ≤ |s|)
    (hd : height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ f) s ≤ u) :
    Reduced q y z |s| u i j a b := by
  have hq := (h.width_iff.mp hw).1
  have ht := cone_walk h hp hz
  have hl := clipped_bill h hp hw hz ha hb hc hg hd
  constructor
  · intro o ho
    linarith only [hl,row_extra hq ht.1 hi' ha (abs_nonneg s) hi ho,
      row_payer hq ht.2 hj' hb (abs_nonneg s) hj]
  intro o ho
  linarith only [hl,row_extra hq ht.2 hj' hb (abs_nonneg s) hj ho,
    row_payer hq ht.1 hi' ha (abs_nonneg s) hi]

end RankBand

end PMix.Fixed
