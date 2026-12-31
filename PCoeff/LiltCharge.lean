module

public import PCoeff.LiltCopy
public import PCoeff.LiltStack

/-! # The cost of an arbitrary failure set for the reduced displacement -/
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


theorem charge (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1) (hz' : 0 ≤ height q (undo l z) i)
    (hi : q.jump y i = -g) (hg : 0 < g) (hb : 4*g ≤ y i) (hs : 4*|s| ≤ y i)
    (he : |e| = |(|s| - n*g)|) (he' : |e| ≤ g/2)
    (hr : Reduces q y (undo l f) i s (n*g) (min |s| (n*g)) v e)
    (hG : MeasurableSet G) (h₁ : G ⊆ strip q y i g e) (h₂ : G ⊆ (good q y v e)ᶜ) :
    y i*height q (undo l z) i*volume.real G ≤ 4*g*volumeLoss p x f s := by
  obtain ⟨M,hM,hM'⟩ := Defect.Riding.Gust.repeats hg hb
  let B := stacked G g (min |s| (n*g)) M
  have hB (a : ℝ) (ha : a ∈ B) :
      a ∈ piece q.top y i ∧ (first s a ∈ piece q.top y i ∧ last s a ∈ piece q.top y i) ∧
        a ∉ good q y (undo l f) s := by
    obtain ⟨u,hu,m,hm,hm',ha'⟩ := unstack ha hg.le hM'
    exact Lilt.copy (h.valid hp) (h.width_iff.mp hw).1 hi hg hb hs he he' hr
      (h₁ hu) (h₂ hu) hm hm' ha'
  have hL := Bank.floor_charge h hp hw hx hz (G:=B)
    (fun a ha ↦ (hB a ha).1) (fun a ha ↦ (hB a ha).2.1)
    (f:=f) (s:=s) (fun a ha ↦ (hB a ha).2.2)
  unfold B at hL
  rw [Lilt.total h₁ hG hg.le] at hL
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hz') measureReal_nonneg).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hL hg.le]

end Lilt
end RankBand
end PMix.Fixed
