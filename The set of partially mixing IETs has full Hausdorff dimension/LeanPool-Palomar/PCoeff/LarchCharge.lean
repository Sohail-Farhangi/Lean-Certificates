module

public import PCoeff.LarchFit
public import PCoeff.LarchTwo

/-! # Two sweeps at different stages -/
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

theorem charge (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hi : m < (itinerary (l++J) j).length) (hj : n < (itinerary l i).length)
    (ha : Signal p r x Y j |s| m) (hb : Signal p q x y i |s| n)
    (hij : i ∉ itinerary J j) (hg : rim p x f s ≤ |s|)
    (hj₁ : r.jump Y j ≤ 0) (hj₂ : |s|-r.jump Y j ≤ Y j)
    (ha' : 0 ≤ a) (ha'' : a ≤ |s|) (hi₁ : q.jump y i ≤ 0) (hi₂ : a-q.jump y i ≤ y i)
    (h₁ : N ≤ (itinerary (l++J) j).length) (h₂ : N ≤ (itinerary l i).length) :
    N * a ≤ volumeLoss p x f s := by
  have hx := ribbon_in (h.append hl) hp hw' hi ha h₁ hj₁ hj₂
  have hy := fit h hp hw hj hb h₂ ha'' hi₁ hi₂
  have h₃ := ribbon_mass (h.append hl) hp hw' hi h₁ (abs_nonneg s) hj₁ hj₂
  have h₄ := ribbon_mass h hp hw hj h₂ ha' hi₁ hi₂
  have ht := measureReal_mono (union_subset hx hy)
    (measure_ne_top_of_subset (sweep_sub ..) (finite_base x))
  have hd := Larch.two h hp hw hl hY hj hi h₂ h₁ hij hj₁ hj₂ hi₁ hi₂
  rw [measureReal_union hd (Larch.measurable h hp hw hj h₂ hi₁ hi₂)
    (measure_ne_top_of_subset (hx.trans (sweep_sub ..)) (finite_base x))
    (measure_ne_top_of_subset (hy.trans (sweep_sub ..)) (finite_base x)),
    h₃,h₄] at ht
  linarith only [ht.trans (rim_sweep hp hw.positive s f N),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]

end Larch
end RankBand
end PMix.Fixed
