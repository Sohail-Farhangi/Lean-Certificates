module

public import PCoeff.LarchCharge

/-! # Full heights against residual clearance -/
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

theorem clearance (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hz : z ∈ cone p) (ht : ∀ i, height p z i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ∉ itinerary J j)
    (hj₁ : r.jump Y j ≤ 0) (hj₂ : |s|-r.jump Y j ≤ Y j)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ |s|) (hi₁ : q.jump y i ≤ 0) (hi₂ : a-q.jump y i ≤ y i) :
    min (height r (undo (l++J) z) j) (height q (undo l z) i) * a ≤ volumeLoss p x f s := by
  have h₀ : product ℝ l *ᵥ undo l z = z := cancel h z
  have h₁ : product ℝ (l++J) *ᵥ undo (l++J) z = z := cancel (h.append hl) z
  obtain ⟨m,hm,ha,_⟩ := report (z:=undo (l++J) z) (K:=1) (h.append hl) hp hw' (by rwa [h₁]) (by rwa [h₁]) |s| j
  obtain ⟨n,hn,hb,_⟩ := report (z:=undo l z) (K:=1) h hp hw (by rwa [h₀]) (by rwa [h₀]) |s| i
  let N := min (itinerary (l++J) j).length (itinerary l i).length
  have hh := Larch.charge h hp hw hl hY hw' hm hn ha hb hij hg hj₁ hj₂ ha₀ ha₁ hi₁ hi₂
    (show N ≤ _ from min_le_left ..) (min_le_right ..)
  have hm' := scale_height (h.append hl) hp (z:=undo (l++J) z)
    (K:=1) (by rwa [h₁]) j
  have hn' := scale_height h hp (z:=undo l z) (K:=1) (by rwa [h₀]) i
  rw [mul_one] at hm' hn'
  refine (mul_le_mul_of_nonneg_right ?_ ha₀).trans hh
  simp only [N,Nat.cast_min]
  exact min_le_min hm' hn'

end Larch
end RankBand
end PMix.Fixed
