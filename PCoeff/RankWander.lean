module

public import PCoeff.RankBack
public import PCoeff.RankObstruction

/-! # The single-count head section is wandering -/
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

variable {Y R : ℕ → ℝ}


def Head (p : Rows (Fin k)) (x f : Fin k → ℝ) (n : ℕ) (d : ℝ) : Set ℝ :=
  {a | Run p x f n d a ∧ ∃ i, a ∈ piece p.top x i ∧ a-d < position p.top x i}

theorem wander (h : Trace p x f Y R) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hd : 0 < d) (ha : a ∈ Head p x f n d) (hc : Run p x f n d c)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] (p.iet x a)))
    (hy : Y 0 = a) (hr : R 0 = rank (p.iet x) n a a)
    (hy' : Y (m+1) = c) (hr' : R (m+1) = rank (p.iet x) n c c) : False := by
  obtain ⟨ha,i,hia,hid⟩ := ha
  have hw := h.along ha hp hx hd.le (by rw [hy,hr])
  have hb := h.back hc hp hx hd.le (fun j _ hj ↦ ha.ceiling hp hx hj (hw j).1)
    (m:=m+1) (by rw [hy',hr',band_on (sub_lt_self _ hd) le_rfl]; linarith)
  have hj (j : ℕ) (hle : j ≤ m+1) : (p.iet x)^[j] a = Y j := by
    induction j with
    | zero => exact hy.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega),(hb j hle).2]
  refine obstruction ha.endpt ((hj (m+1) le_rfl).trans hy') hi hid hia.1
    ((ha.left hp hx i).trans (hc.left hp hx i).symm) ?_
  intro l hl
  rw [hj _ (by omega)]
  exact (hw l).2.trans_lt (hb (l+1) (by omega)).1

end RankBand

end PMix.Fixed
