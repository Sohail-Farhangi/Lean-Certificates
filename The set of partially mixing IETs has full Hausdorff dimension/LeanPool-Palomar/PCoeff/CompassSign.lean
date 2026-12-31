module

public import PCoeff.CompassWind

/-! # Opposite signs at reflected positions with a strict contribution at the midpoint -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


theorem mirror_low (h₀ : ¬ Ahead p x 0) (L t : ℝ) :
    wind p x L t + wind p x L (L-t) ≤ 0 := by
  by_cases h : Ahead p x (L-2*t)
  · have h' : Ahead p x (2*(L-t)-L) := by rwa [show 2*(L-t)-L=L-2*t by ring]
    rw [h.direct,h'.back h₀]
    norm_num
  by_cases h' : Ahead p x (L-2*(L-t))
  · have hh : Ahead p x (2*t-L) := by rwa [show 2*t-L=L-2*(L-t) by ring]
    rw [hh.back h₀,h'.direct]
    norm_num
  rw [wind,wind,ite_eq_right h,ite_eq_right h']
  split_ifs <;> norm_num

theorem mirror_high_one (h : Ahead p x J) (ht : t+u=L-J)
    (hl : wind p x L t < 0) : wind p x L u = 1 := by
  have hh : 2*t = L ∨ Ahead p x (2*t-L) := by
    rw [wind] at hl
    split_ifs at hl <;> first | assumption | norm_num at hl
  apply Ahead.direct
  rcases hh with hh|hh
  · rw [show L-2*u=J+J by linarith]
    exact h.add h
  rw [show L-2*u=J+J+(2*t-L) by linarith]
  exact (h.add h).add hh

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
