module

public import PCoeff.CompassSign

/-! # The two inequalities for an elementary pair in a branch -/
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


theorem mirror_high (h : Ahead p x J) (ht : t+u=L-J) :
    0 ≤ wind p x L t + wind p x L u := by
  rcases lt_or_ge (wind p x L t) 0 with hh|hh
  · rw [mirror_high_one h ht hh]
    linarith only [(wind_bounds p x L t).1]
  rcases lt_or_ge (wind p x L u) 0 with hg|hg
  · rw [mirror_high_one h ((add_comm u t).trans ht) hg]
    linarith only [(wind_bounds p x L u).1]
  exact add_nonneg hh hg

theorem mirror_axis (h : Ahead p x J) (ht : t+t=L-J) : wind p x L t = 1 := by
  apply Ahead.direct
  rwa [show L-2*t=J by linarith]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
