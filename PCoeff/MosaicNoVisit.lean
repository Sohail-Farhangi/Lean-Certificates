module

public import PCoeff.MosaicCandidate

/-! # Excluding marked classes that enter a short interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


variable {D δ : ℝ}

def Clear (p : Rows (Fin k)) (w : Fin k) (z : Fin k → ℝ) (D δ : ℝ) (x : Fin k → ℝ) :=
  ∀ u : List (Fin k), 0 < u.length → (u.length:ℝ) ≤ 1+D →
    δ ≤ |u.length * (z ⬝ᵥ x) - cost z u * period p w x|

theorem Close.no_visit (H : Close p x v s D n) (h : Rail p w)
    (hx : ∀ i, 0 < x i) (hp : 0 < period p w x)
    (hn : D < n * period p w x) (ht : 2 * (n * period p w x) ≤ x w)
    (hc : 0 ≤ C) (hz : ∀ j, |height p τ j| ≤ C) (hw : height p τ w = 0)
    (he : Clear p w (height p τ) D δ x)
    (hN : 2 * ((1+D)*C) * D < n * δ) (hu : u ∈ eligible p v) :
    visits w u = 0 := by
  have hd := (abs_nonneg _).trans H.bound
  have ha := h.last_eq x
  change period p w x + _ = _ at ha
  have hb := H.limit h hx hp hn (by linarith only [ht,hn,hd]) hu
  by_contra! hj
  have hh := he (prune w u) (by rw [prune_length]; omega) (by rw [prune_length]; exact hb)
  rw [prune_length,prune_cost hw] at hh
  have hm : (n:ℝ) * period p w x + max s 0 ≤ ∑ i, x i := by
    have hs := max_le ((le_abs_self s).trans H.bound) hd
    linarith only [hs,ha,hp,ht,hn]
  have hi := discrepancy h hx hp hc hz hw hu.2 hm
  refine hN.not_ge (((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans hi).trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hc) (by norm_num))
    H.miss measureReal_nonneg (by positivity)

end Mosaic

end PMix.Fixed
