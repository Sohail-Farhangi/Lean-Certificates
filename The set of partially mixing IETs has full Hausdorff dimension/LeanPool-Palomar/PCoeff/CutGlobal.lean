module

public import PCoeff.CutBill
public import PCoeff.CutPath

/-! # An obstruction valid beyond arbitrary narrow wins -/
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


theorem global_bill (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ha : ∀ i, Suspend.up q z i ≤ a) (hb : ∀ i, dn q z i ≤ b) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hg : rim p x (product ℝ l *ᵥ f) s ≤ |s|)
    (hd : height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ f) s ≤ u) :
    minimumBill q y z |s| + min a b * (|s| - rim q y f s) ≤ (a+b)*|s| + u := by
  have hq := h.valid hp
  have hc : Caps q z (max a b) :=
    fun j ↦ ⟨(ha j).trans (le_max_left ..),(hb j).trans (le_max_right ..)⟩
  have hh := (hc.walk h hp hw hz f s).2
  have ht := payment hq (h.width_iff.mp hw).1 (cone_walk h hp hz) ha hb f s
  have he : height p (product ℝ l *ᵥ z) ⬝ᵥ x = height q z ⬝ᵥ y := by
    rw [(h.width_iff.mp hw).2,transport_area h hp,cancel' h]
  rcases le_total a b with h'|h'
  · rw [max_eq_right h'] at hh
    rw [min_eq_left h']
    linarith only [hh,ht,he,hd,mul_le_mul_of_nonneg_left hg hb₀]
  rw [max_eq_left h'] at hh
  rw [min_eq_right h']
  linarith only [hh,ht,he,hd,mul_le_mul_of_nonneg_left hg ha₀]

end RankBand

end PMix.Fixed
