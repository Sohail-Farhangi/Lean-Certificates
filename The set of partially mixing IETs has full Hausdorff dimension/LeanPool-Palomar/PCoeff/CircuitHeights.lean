module

public import PCoeff.CircuitFlag

/-! # A full-height estimate for both columns -/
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

theorem heights (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ≠ j) (hs : |s| ≤ y i) :
    min (height q z i) (height q z j) *
      (min (y j) |s| - |q.jump y i|) ≤ 2*volumeLoss p x f s := by
  have h₁ := flag h hp hw hz ht hg hij hs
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
  have h₂ := flag hr (valid_turn hp) hd ha hb hc hij (by rwa [abs_neg])
  have he : (turn q).jump y i = -q.jump y i := by simp [Rows.jump,turn]
  rw [Mirror.vertical,Mirror.upper,he,abs_neg,abs_neg,volumeLoss,
    Mirror.matched hp hw.positive] at h₂
  have h₃ := cone_walk h hp hz
  have h₄ := height_nn h₃ i
  have h₅ := h₃.1 j
  have h₆ := h₃.2 j
  have hl : min (height q z i) (height q z j) ≤
      min (height q z i) (Suspend.up q z j) + min (height q z i) (dn q z j) := by
    rw [height_eq q z j]
    grind
  rcases le_total 0 (min (y j) |s| - |q.jump y i|) with ht'|ht'
  · refine (mul_le_mul_of_nonneg_right hl ht').trans ?_
    rw [add_mul,two_mul]
    exact add_le_add h₁ h₂
  exact (mul_nonpos_of_nonneg_of_nonpos (le_min h₄ (height_nn h₃ _)) ht').trans
    (mul_nonneg zero_le_two measureReal_nonneg)

end Circuit
end RankBand
end PMix.Fixed
