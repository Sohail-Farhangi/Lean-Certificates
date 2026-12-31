module

public import PCoeff.CompassLocal

/-! # A positive sign sum over the layers of a single branch -/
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

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}


variable {O : Span}

theorem earn_diagonal (h : Ahead p x J) (he : O.lo+O.hi=L-J) (P Q : Span) :
    (if Q = P then 2*(if P.live ((O.lo+O.hi)/2) then (1:ℝ) else 0) else 0) ≤
      localEarn p x L O P Q + localEarn p x L O Q P := by
  have ht := (near_swap O P Q).trans he
  by_cases h' : Q = P
  · subst Q
    rw [ite_eq_left rfl,localEarn,local_self]
    by_cases hw : P.live ((O.lo+O.hi)/2)
    · rw [ite_eq_left hw,ite_eq_left hw,mirror_axis h ht]
      norm_num
    simp [hw]
  rw [ite_eq_right h',localEarn,localEarn,← local_swap O P Q]
  by_cases hl : localPair O P Q
  · rw [ite_eq_left hl,ite_eq_left hl]
    exact mirror_high h ht
  simp [hl]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
