module

public import PCoeff.LiltShortfall
public import PCoeff.LiltFund
public import PCoeff.LiltCharge

/-! # Two-head pricing for a displacement reduced by any multiple of the jump -/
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


theorem two (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1) (hz' : 0 ≤ height q (undo l z) i)
    (hf : Fund p x) (hi : q.jump y i = -g) (hg : 0 < g) (hb : 4*g ≤ y i) (hs : 4*|s| ≤ y i)
    (hj : L q y j + y j = L q y i)
    (he : |(|s| - n*g)| ≤ g/2)
    (hc : c ≤ |(|s| - n*g)|) (hu : c ≤ y j) (hv : c ≤ g-y j) (f : Fin k → ℝ) :
    y i*height q (undo l z) i*c ≤ 4*g*volumeLoss p x f s := by
  have hy := (h.width_iff.mp hw).1
  by_cases h₀ : 0 < c
  · obtain ⟨v,e,he₁,hr⟩ := reduce (h.valid hp) hy hi hg (h₀.trans_le hc) he (undo l f)
    rw [← he₁] at hc he
    obtain ⟨G,hG,h₁,h₂,hh⟩ := shortfall (h.valid hp) hy (by linarith only [he,hb,hg])
      hj hc hu hv he (hf.walk hp h hw e (h₀.trans_le hc) v)
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (hy i).le hz')).trans
      (charge h hp hw hx hz hz' hi hg hb hs he₁ he hr hG h₁ h₂)
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hy i).le hz') (le_of_not_gt h₀)).trans
    (mul_nonneg (by positivity) measureReal_nonneg)

end Lilt
end RankBand
end PMix.Fixed
