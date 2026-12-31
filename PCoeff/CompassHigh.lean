module

public import PCoeff.CompassDiagonal

/-! # A lower bound by all layers through a branch center -/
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

def localTotal (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) (D : Finset Span) (O : Span) :=
  ∑ P ∈ D, ∑ Q ∈ D, localEarn p x L O P Q

theorem payout_high (h : Ahead p x J) (he : O.lo+O.hi=L-J) (R : Finset Span) :
    layers R ((O.lo+O.hi)/2) ≤ localTotal p x L R O := by
  have hl (P) (hp : P ∈ R) :
      2*(if P.live ((O.lo+O.hi)/2) then (1:ℝ) else 0) ≤
      ∑ Q ∈ R, (localEarn p x L O P Q + localEarn p x L O Q P) := by
    simpa only [Finset.sum_ite_eq',ite_eq_left hp] using
      (Finset.sum_le_sum (s:=R) (fun Q _ ↦ earn_diagonal h he P Q))
  have hh := Finset.sum_le_sum hl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  rw [Finset.sum_comm (s:=R) (t:=R) (f:=fun P Q ↦ localEarn p x L O Q P)] at hh
  unfold localTotal layers
  linarith only [hh]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
