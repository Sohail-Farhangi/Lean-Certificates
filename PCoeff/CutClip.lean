module

public import PCoeff.CutGlobal

/-! # Charging only up to the largest supported height on each row -/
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


def clipped (z : Fin k → ℝ) (a : ℝ) : Fin k → ℝ := fun i ↦ min (z i) a

theorem clipped_row (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (G : Set ℝ) (A : List (Fin k)) :
    billRow x (clipped z a) d ≤ tally Gᶜ A x z + a * heads G A x d := by
  refine (row_payment hx (fun i ↦ le_min (hz i) ha) (fun i ↦ min_le_right _ _)
    hd G A).trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg

theorem row_pair (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Fin k → ℝ) (s : ℝ) :
    billRow x (clipped (Suspend.up p z) a) |s| + billRow x (clipped (dn p z) b) |s| ≤
      height p z ⬝ᵥ x - value p x z f s + (a+b) * rim p x f s := by
  have ht := clipped_row hx hz.1 ha (abs_nonneg s) (good p x f s) p.top
  have hl := clipped_row hx hz.2 hb (abs_nonneg s) (good p x f s) p.bottom
  rw [← rim_both hp hx] at hl
  have he := weight_compl (meas_good p x f s) p hx z
  rw [value]
  unfold Edge.weight at he ⊢
  unfold rim at hl ⊢
  linarith only [ht,hl,he]

theorem clipped_bill (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Caps q z (a+b))
    (hg : rim p x (product ℝ l *ᵥ f) s ≤ |s|)
    (hd : height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ f) s ≤ u) :
    billRow y (clipped (Suspend.up q z) a) |s| +
      billRow y (clipped (dn q z) b) |s| ≤ (a+b)*|s| + u := by
  have hh := (hc.walk h hp hw hz f s).2
  have ht := row_pair (h.valid hp) (h.width_iff.mp hw).1 (cone_walk h hp hz) ha hb f s
  have he : height p (product ℝ l *ᵥ z) ⬝ᵥ x = height q z ⬝ᵥ y := by
    rw [(h.width_iff.mp hw).2,transport_area h hp,cancel' h]
  linarith only [hh,ht,he,hd,mul_le_mul_of_nonneg_left hg (add_nonneg ha hb)]

end RankBand

end PMix.Fixed
