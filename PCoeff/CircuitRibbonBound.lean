module

public import PCoeff.CircuitRibbonSeparate

/-! # Full payment by a leftward jump with enough width -/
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


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

theorem ribbon_bound (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : m < (itinerary l i).length) (hj : n < (itinerary l j).length)
    (ha : Signal p q x y i |s| m) (hb : Signal p q x y j |s| n)
    (hij : i ≠ j) (hg : rim p x f s ≤ |s|)
    (hj₁ : q.jump y i ≤ 0) (hj₂ : |s|-q.jump y i ≤ y i)
    (h₁ : N ≤ (itinerary l i).length) (h₂ : N ≤ n+1) :
    N * min (y j) |s| ≤ volumeLoss p x f s := by
  have hx := ribbon_in h hp hw hi ha h₁ hj₁ hj₂
  have h₃ := ribbon_mass h hp hw hi h₁ (abs_nonneg s) hj₁ hj₂
  have h₄ := shelf_mass h hp hw (Nat.succ_le_of_lt hj) (abs_nonneg s) (n+1-N)
  have hl := measureReal_mono (union_subset hx (hb.inside h hp hw N))
    (measure_ne_top_of_subset (sweep_sub ..) (finite_base x))
  have hd := ribbon_separate h hp hw hi h₁ (Nat.succ_le_of_lt hj) hij hj₁ hj₂ (n+1-N)
  rw [measureReal_union hd h₄.1
    (measure_ne_top_of_subset (hx.trans (sweep_sub ..)) (finite_base x))
    (measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x)),
    h₃,h₄.2,show n.succ-(n+1-N) = N by omega] at hl
  linarith only [hl.trans (rim_sweep hp hw.positive s f N),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]

end Circuit
end RankBand
end PMix.Fixed
