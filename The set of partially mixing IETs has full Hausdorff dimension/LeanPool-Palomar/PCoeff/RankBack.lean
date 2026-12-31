module

public import PCoeff.RankTrace

/-! # Backward comparison forces a genuine itinerary -/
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


theorem Trace.back (h : Trace p x f Y R) (hc : Run p x f n d c) (hp : p.Valid)
    (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (hw : ∀ j, ∀ i, R j ∈ piece p.top f i → Y j < position p.top x i + x i)
    (he : R m < rank (p.iet x) n c (Y m) + band c d (Y m)) :
    ∀ j < m, R j < rank (p.iet x) n c (Y j) ∧ Y (j+1) = p.iet x (Y j) := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    obtain ⟨i,hi,h₁,h₂⟩ := h m
    rw [h₁,h₂] at he
    have hy : Y m ∈ piece p.top x i := ⟨(hc.floor hp hx hi he).le,hw m i hi⟩
    rw [hc.jump hp hx hy] at he
    have hh := lt_of_add_lt_add_right he
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|rfl
    · exact ih (hh.trans_le (le_add_of_nonneg_right (band_nn hd _ _))) j hl
    exact ⟨hh, h₂.trans (hp.iet_apply hx hy).symm⟩

end RankBand

end PMix.Fixed
