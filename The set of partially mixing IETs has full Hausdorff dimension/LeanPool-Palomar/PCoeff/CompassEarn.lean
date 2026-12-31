module

public import PCoeff.CompassWind
public import PCoeff.CompassCenter

/-! # A signed value for each overlap and its endpoint bound -/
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


def earn (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (P Q : Span) : ℝ :=
  if P.meets Q L then wind p x L (P.mid Q L) else 0

def pairCost (L : ℝ) (P Q : Span) :=
  probe L (P.lo+Q.lo) - probe L (P.hi+Q.hi)

def payout (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (D E : Finset Span) :=
  ∑ P ∈ D, ∑ Q ∈ E, earn p x L P Q

theorem pair_symm (P Q : Span) (L : ℝ) : pairCost L Q P = pairCost L P Q := by
  rw [pairCost,pairCost,add_comm Q.lo,add_comm Q.hi]

theorem earn_le (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (P Q : Span) :
    earn p x L P Q ≤ pairCost L P Q := by
  rw [earn,pairCost,probe,probe]
  split
  next h =>
    rw [ite_eq_left h.1,ite_eq_right h.2.not_gt,sub_zero]
    exact (wind_bounds ..).2
  split_ifs <;> norm_num
  linarith [P.lt,Q.lt]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
