module

public import PCoeff.CutPrice
public import PCoeff.CutCaps

/-! # A pathwise accounting inequality with one boundary term -/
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


theorem Caps.step (hc : Caps q z K) (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (f : Fin k → ℝ) (s : ℝ) :
    rim q y f s ≤ rim p x (e.matrix ℝ *ᵥ f) s ∧
    value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ f) s - value q y z f s ≤
      K * (rim p x (e.matrix ℝ *ᵥ f) s - rim q y f s) := by
  have hh : rim q y f s ≤ rim p x (e.matrix ℝ *ᵥ f) s := by
    rw [rim_step he hp hw]
    exact le_add_of_nonneg_right measureReal_nonneg
  refine ⟨hh,?_⟩
  rw [price_step he hp hw hz]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ measureReal_nonneg) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hc.amount (signed he hp _) hz) (sub_nonneg.mpr hh))

theorem Caps.earlier (hc : Caps q z K) (h : Walk p l q) (hp : p.Valid)
    (hz : product ℝ l *ᵥ z ∈ cone p) : Caps p (product ℝ l *ᵥ z) K := by
  induction h with
  | nil => simpa [product] using hc
  | @cons p r q e l he _ ih =>
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← Matrix.mulVec_mulVec] at hz ⊢
    exact (ih hc (he.valid hp) (cone_step (signed he hp _) hz)).before (signed he hp _) hz

theorem Caps.walk (hc : Caps q z K) (h : Walk p l q) (hp : p.Valid)
    (hw : Widths l x y) (hz : product ℝ l *ᵥ z ∈ cone p) (f : Fin k → ℝ) (s : ℝ) :
    rim q y f s ≤ rim p x (product ℝ l *ᵥ f) s ∧
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ f) s - value q y z f s ≤
      K * (rim p x (product ℝ l *ᵥ f) s - rim q y f s) := by
  induction h generalizing x with
  | nil => simp [hw.2,product]
  | @cons p r q e l he h ih =>
    obtain ⟨w,hs,hw⟩ := hw
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← Matrix.mulVec_mulVec] at hz
    have hr := he.valid hp
    have hc' := cone_step (signed he hp _) hz
    have ht := ih hc hr hw hc'
    have hu := (hc.earlier h hr hc').step he hp hs hz (product ℝ l *ᵥ f) s
    simp only [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← Matrix.mulVec_mulVec]
    exact ⟨ht.1.trans hu.1,by linarith only [ht.2,hu.2]⟩

end RankBand

end PMix.Fixed
