module

public import PCoeff.LarchClearance

/-! # The lower-row form of the residual clearance estimate -/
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

theorem flipped (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hz : z ∈ cone p) (ht : ∀ i, height p z i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ∉ itinerary J j)
    (hj₁ : 0 ≤ r.jump Y j) (hj₂ : |s|+r.jump Y j ≤ Y j)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ |s|) (hi₁ : 0 ≤ q.jump y i) (hi₂ : a+q.jump y i ≤ y i) :
    min (height r (undo (l++J) z) j) (height q (undo l z) i) * a ≤ volumeLoss p x f s := by
  have ha : -z ∈ cone (turn p) := by
    rw [cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (-z) i ≤ 1 := by rwa [Mirror.vertical]
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have h₁ := Mirror.widths (h.append hl) hw'
  rw [List.map_append] at h₁
  have h₃ : i ∉ itinerary (J.map Mirror.change) j := by
    rwa [Gate.Bay.Bend.word,List.mem_reverse]
  have he : (turn r).jump Y j = -r.jump Y j := by simp [Rows.jump,turn]
  have he' : (turn q).jump y i = -q.jump y i := by simp [Rows.jump,turn]
  have h₄ := Larch.clearance (Mirror.walk h) (valid_turn hp) (Mirror.widths h hw)
    (Mirror.walk hl) (Mirror.widths hl hY) h₁ ha hb hc h₃
    (by rw [he]; exact neg_nonpos.mpr hj₁) (by rwa [he,abs_neg,sub_neg_eq_add])
    ha₀ (by rwa [abs_neg]) (by rw [he']; exact neg_nonpos.mpr hi₁) (by rwa [he',sub_neg_eq_add])
  rw [← List.map_append,map_neg,map_neg,Mirror.vertical,Mirror.vertical,
    volumeLoss,Mirror.matched hp hw.positive] at h₄
  simp only [undo,Mirror.mat] at h₄ ⊢
  exact h₄

end Larch
end RankBand
end PMix.Fixed
