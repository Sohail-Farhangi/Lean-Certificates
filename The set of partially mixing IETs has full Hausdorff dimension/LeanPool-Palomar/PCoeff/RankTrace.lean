module

public import PCoeff.RankRun

/-! # Ranks along the auxiliary interval exchange -/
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


theorem Run.carry (h : Run p x f n d a) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hr : r ∈ piece p.top f i) (he : rank (p.iet x) n a y ≤ r) :
    rank (p.iet x) n a (y+p.jump x i) + band a d (y+p.jump x i) ≤ r+p.jump f i := by
  by_contra! hh
  have hy : y ∈ piece p.top x i := ⟨(h.floor hp hx hr hh).le,h.ceiling hp hx hr he⟩
  rw [h.jump hp hx hy] at hh
  exact he.not_gt (lt_of_add_lt_add_right hh)

def Trace (p : Rows (Fin k)) (x f : Fin k → ℝ) (Y R : ℕ → ℝ) : Prop :=
  ∀ l, ∃ i, R l ∈ piece p.top f i ∧ R (l+1) = R l + p.jump f i ∧
    Y (l+1) = Y l + p.jump x i

variable {Y R : ℕ → ℝ}


theorem Trace.along (h : Trace p x f Y R) (ha : Run p x f n d a) (hp : p.Valid)
    (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (he : rank (p.iet x) n a (Y 0) ≤ R 0) (l : ℕ) :
    rank (p.iet x) n a (Y l) ≤ R l ∧
    rank (p.iet x) n a (Y (l+1)) + band a d (Y (l+1)) ≤ R (l+1) := by
  have hm : rank (p.iet x) n a (Y l) ≤ R l := by
    induction l with
    | zero => exact he
    | succ l ih =>
      obtain ⟨i,hi,h₁,h₂⟩ := h l
      rw [h₁,h₂]
      exact (le_add_of_nonneg_right (band_nn hd _ _)).trans (ha.carry hp hx hi ih)
  refine ⟨hm,?_⟩
  obtain ⟨i,hi,h₁,h₂⟩ := h l
  rw [h₁,h₂]
  exact ha.carry hp hx hi hm

end RankBand

end PMix.Fixed
