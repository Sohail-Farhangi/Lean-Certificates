module

public import PCoeff.CompassAxis
public import PCoeff.CompassCancel

/-! # The local overlap with the reflection in one branch -/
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


def nearMid (O P Q : Span) :=
  (max O.lo (P.atLeft Q (O.lo+O.hi)) + min O.hi (P.atRight Q (O.lo+O.hi)))/2

def localPair (O P Q : Span) : Prop :=
  max O.lo (P.atLeft Q (O.lo+O.hi)) < min O.hi (P.atRight Q (O.lo+O.hi))

def localEarn (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (O P Q : Span) : ℝ :=
  if localPair O P Q then wind p x L (nearMid O P Q) else 0

variable {O : Span}

theorem mirror_left (O P Q : Span) :
    max O.lo (P.atLeft Q (O.lo+O.hi)) + min O.hi (Q.atRight P (O.lo+O.hi)) =
      O.lo+O.hi := by
  have he : P.atLeft Q (O.lo+O.hi) + Q.atRight P (O.lo+O.hi) = O.lo+O.hi := by
    unfold Span.atLeft Span.atRight
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [max_def,min_def]
  split_ifs <;> linarith

theorem near_swap (O P Q : Span) :
    nearMid O P Q + nearMid O Q P = O.lo + O.hi := by
  unfold nearMid
  linarith only [mirror_left O P Q,mirror_left O Q P]

theorem local_swap (O P Q : Span) : localPair O P Q ↔ localPair O Q P := by
  unfold localPair
  constructor <;> intro h <;> linarith only [h,mirror_left O P Q,mirror_left O Q P]

theorem local_self (O P : Span) : localPair O P P ↔ P.live ((O.lo+O.hi)/2) := by
  simp only [localPair,Span.atLeft,Span.atRight,Span.live,max_lt_iff,lt_min_iff]
  have ho := O.lt
  have hp := P.lt
  constructor
  · rintro ⟨_,⟨_,_,h⟩,_,h',_⟩
    constructor <;> linarith
  rintro ⟨h,h'⟩
  exact ⟨⟨ho,by linarith,by linarith⟩,⟨by linarith,hp,by linarith⟩,by linarith,
    by linarith,by linarith⟩

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
