module

public import PCoeff.SpindleRoom
public import PCoeff.SpindleStages

/-! # Opposite-edge estimate without a final remainder condition -/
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


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


theorem cost (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hh : rim p x f s ≤ |s|) (hg : 0 < g) (hd : q.jump y i = -g)
    (hu : y j + position q.top y j ≤ position q.top y i)
    (hl : position q.top y i + |s| ≤ position q.top y j + g)
    (hb : 3*g ≤ y i) :
    y i * height q z i * min (y j) |s| ≤ (3*g)*volumeLoss p x f s := by
  obtain ⟨n,hn,hn'⟩ := room hg hb
  have hj := (h.width_iff.mp hw).1 j
  have hij : i ≠ j := by rintro rfl; linarith only [hj,hu]
  have hs : |s| ≤ g := by linarith only [hj,hu,hl]
  have he := stages h hp hw (report h hp hw hz ht _) hij hh hg
    (fit hg (abs_nonneg _) hj hd hu hl (by linarith only [hs,hn']))
  rw [min_eq_right (show |s| ≤ y i by linarith only [hb,hg,hs]),
    add_comm |s|,add_sub_cancel_right,Nat.cast_mul] at he
  have ha := scale_height h hp ht i
  rw [mul_one] at ha
  have hm := mul_le_mul hn ha (height_nn (cone_walk h hp hz) i) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 3*g by positivity),
    mul_le_mul_of_nonneg_right hm (le_min hj.le (abs_nonneg s))]

end Spindle
end RankBand
end PMix.Fixed
