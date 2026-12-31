module

public import PCoeff.CircuitRibbonBound

/-! # Full height against the other upper flags -/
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

theorem top (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ≠ j) (hj₁ : q.jump y i ≤ 0) (hj₂ : |s|-q.jump y i ≤ y i) :
    min (height q z i) (Suspend.up q z j) *
      min (y j) |s| ≤ volumeLoss p x f s := by
  obtain ⟨m,hm,ha,_⟩ := report h hp hw hz ht |s| i
  obtain ⟨n,hn,hb,hb'⟩ := report h hp hw hz ht |s| j
  let N := min (itinerary l i).length (n+1)
  have hh := ribbon_bound h hp hw hm hn ha hb hij hg hj₁ hj₂
    (show N ≤ _ from min_le_left ..) (min_le_right ..)
  have h₁ := le_min ((h.width_iff.mp hw).1 j).le (abs_nonneg s)
  have hm' := scale_height h hp ht i
  rw [mul_one] at hm'
  rw [mul_one] at hb'
  refine (mul_le_mul_of_nonneg_right ?_ h₁).trans hh
  simp only [N,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  exact min_le_min hm' hb'

end Circuit
end RankBand
end PMix.Fixed
