module

public import PCoeff.CircuitTop

/-! # Reflecting the full-width construction -/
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


open Shape

theorem bottom (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ≠ j) (hj₁ : 0 ≤ q.jump y i)
    (hj₂ : |s|+q.jump y i ≤ y i) :
    min (height q z i) (dn q z j) * min (y j) |s| ≤ volumeLoss p x f s := by
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ 1 := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have hr := Mirror.walk h
  have hd := Mirror.widths h hw
  have he : (turn q).jump y i = -q.jump y i := by simp [Rows.jump,turn]
  have h₂ := Circuit.top hr (valid_turn hp) hd ha hb hc hij (by rw [he]; exact neg_nonpos.mpr hj₁)
    (by rwa [abs_neg,he,sub_neg_eq_add])
  rwa [Mirror.vertical,Mirror.upper,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at h₂

end Circuit
end RankBand
end PMix.Fixed
