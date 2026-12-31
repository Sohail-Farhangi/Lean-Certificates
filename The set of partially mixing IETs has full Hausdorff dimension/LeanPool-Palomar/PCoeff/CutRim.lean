module

public import PCoeff.CutHead

/-! # Side-independent successful boundary mass -/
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


def rim (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) :=
  heads (good p x f s) p.top x |s|

theorem rim_both (hp : p.Valid) (hx : ∀ i, 0 < x i) (f : Fin k → ℝ) (s : ℝ) :
    rim p x f s = heads (good p x f s) p.bottom x |s| := by
  unfold rim
  rcases le_total s 0 with hs|hs
  · simpa only [neg_neg,abs_of_nonpos hs] using both_rows hp hx (neg_nonneg.mpr hs) f
  have h := both_rows (Prism.Shape.valid_turn hp) hx hs f
  rw [Mirror.matched hp hx] at h
  rw [abs_of_nonneg hs]
  exact h.symm

theorem rim_win (hp : p.Valid) (hx : ∀ i, 0 < x i) (f : Fin k → ℝ) (s : ℝ)
    (σ : Side) :
    rim p x f s = heads (good p x f s) (p.winning σ) x |s| := by
  cases σ with
  | top => rfl
  | bottom => exact rim_both hp hx f s

end RankBand

end PMix.Fixed
