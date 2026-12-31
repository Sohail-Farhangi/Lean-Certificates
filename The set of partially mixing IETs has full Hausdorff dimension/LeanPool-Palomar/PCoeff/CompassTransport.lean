module

public import PCoeff.CompassAlign

/-! # A local reflected score is unchanged by transporting the second layer -/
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

theorem read_left (O : Span) (b : ℝ) :
    O.lo+O.hi-min O.hi b = max O.lo (O.lo+O.hi-b) := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem read_right (O : Span) (a : ℝ) :
    O.lo+O.hi-max O.lo a = min O.hi (O.lo+O.hi-a) := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem read_local (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (O P Q : Span) :
    readPair p x L O P (max O.lo Q.lo) (min O.hi Q.hi) = localEarn p x L O P Q := by
  simp only [readPair,read_left,read_right,localEarn,nearMid,localPair,Span.atLeft,
    Span.atRight,max_left_comm P.lo O.lo,min_left_comm P.hi O.hi]
  rfl

theorem read_shift (h : O.lo+O.hi=L-J) (p : Rows (Fin k)) (x : Fin k → ℝ) (P Q : Span) :
    readPair p x L O P (max O.lo (Q.lo-J)) (min O.hi (Q.hi-J)) =
      clipEarn p x L O P Q := by
  simp only [readPair,read_left,read_right,clipEarn,Span.atLeft,Span.atRight,
    max_left_comm P.lo O.lo,min_left_comm P.hi O.hi]
  simp only [h,sub_sub_sub_cancel_right]
  rfl

theorem aligned (h : O.lo+O.hi=L-J) (ha : Align O J D E) (p : Rows (Fin k)) (x : Fin k → ℝ) :
    localTotal p x L D O = ∑ P ∈ D, ∑ Q ∈ E, clipEarn p x L O P Q := by
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simpa only [read_local,read_shift h] using
    ha (readPair p x L O P) (read_zero p x L O P)

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
