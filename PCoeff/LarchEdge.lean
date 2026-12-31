module

public import PCoeff.LarchApart

/-! # Charging earlier flags against a full terminal ribbon -/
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


namespace Larch
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


open Shape

open Circuit

theorem edge (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hi : m < (itinerary (l++J) j).length) (hj : n < (itinerary l i).length)
    (ha : Signal p r x Y j |s| m) (hb : Signal p q x y i |s| n)
    (hij : i ∉ itinerary J j) (hg : rim p x f s ≤ |s|)
    (hj₁ : r.jump Y j ≤ 0) (hj₂ : |s|-r.jump Y j ≤ Y j)
    (h₁ : N ≤ (itinerary (l++J) j).length) (h₂ : N ≤ n+1) :
    N * min (y i) |s| ≤ volumeLoss p x f s := by
  have hx := ribbon_in (h.append hl) hp hw' hi ha h₁ hj₁ hj₂
  have h₃ := ribbon_mass (h.append hl) hp hw' hi h₁ (abs_nonneg s) hj₁ hj₂
  have h₄ := shelf_mass h hp hw (Nat.succ_le_of_lt hj) (abs_nonneg s) (n+1-N)
  have ht := measureReal_mono (union_subset hx (hb.inside h hp hw N))
    (measure_ne_top_of_subset (sweep_sub ..) (finite_base x))
  have hd := Larch.apart (M:=n+1-N) h hp hw hl hY (Nat.succ_le_of_lt hj) hi h₁ hij hj₁ hj₂
  rw [measureReal_union hd h₄.1
    (measure_ne_top_of_subset (hx.trans (sweep_sub ..)) (finite_base x))
    (measure_ne_top_of_subset (shelf_base h hp hw ..) (finite_base x)),
    h₃,h₄.2,show n.succ-(n+1-N) = N by omega] at ht
  linarith only [ht.trans (rim_sweep hp hw.positive s f N),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]

end Larch
end RankBand
end PMix.Fixed
