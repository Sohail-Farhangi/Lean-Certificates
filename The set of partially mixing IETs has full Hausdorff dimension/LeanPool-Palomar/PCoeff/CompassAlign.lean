module

public import PCoeff.CompassHigh

/-! # Matching clipped layers by all tests on the two endpoints -/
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

def Align (O : Span) (J : ℝ) (D E : Finset Span) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, (∀ a b, b ≤ a → f a b = 0) →
  (∑ P ∈ D, f (max O.lo P.lo) (min O.hi P.hi)) =
  ∑ Q ∈ E, f (max O.lo (Q.lo-J)) (min O.hi (Q.hi-J))

def clipEarn (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (O P Q : Span) :=
  if max O.lo (P.atLeft Q L) < min O.hi (P.atRight Q L) then
    wind p x L ((max O.lo (P.atLeft Q L) + min O.hi (P.atRight Q L))/2) else 0

def readPair (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (O P : Span) (a b : ℝ) :=
  let c := max P.lo (O.lo+O.hi-b)
  let d := min P.hi (O.lo+O.hi-a)
  if c < d then wind p x L ((c+d)/2) else 0

theorem read_zero (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (O P : Span)
    (a b : ℝ) (h : b ≤ a) : readPair p x L O P a b = 0 :=
  ite_eq_right (not_lt.mpr ((min_le_right ..).trans
    ((sub_le_sub_left h _).trans (le_max_right ..))))

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
