module

public import PCoeff.SpindleCost
public import PCoeff.TideRows

/-! # A reflected version for the opposite orientation -/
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


open Shape

theorem mirror (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hh : rim p x f s ≤ |s|) (hg : 0 < g) (hd : (turn q).jump y i = -g)
    (hu : y j + position q.bottom y j ≤ position q.bottom y i)
    (hl : position q.bottom y i + |s| ≤ position q.bottom y j + g)
    (hb : 3*g ≤ y i) :
    y i * height q z i * min (y j) |s| ≤ (3*g)*volumeLoss p x f s := by
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have ha' : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ 1 := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hh
  have he := cost (Mirror.walk h) (valid_turn hp) (Mirror.widths h hw) ha ha' hc hg hd
    hu (by rw [abs_neg]; exact hl) hb
  rwa [Mirror.vertical,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at he

end Spindle
end RankBand
end PMix.Fixed
