module

public import PCoeff.CompassEarn

/-! # What is added by adjoining the two exterior intervals -/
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


def fees (L : ℝ) (P Q : Span) (R : Finset Span) :=
  pairCost L P Q + (∑ T ∈ R, pairCost L P T) + (∑ T ∈ R, pairCost L Q T)

theorem insert_two (hp : P ∉ R) (hq : Q ∉ R) (p : Rows (Fin k)) (x : Fin k → ℝ) (L : ℝ) :
    payout p x L (insert P R) (insert Q R) ≤ fees L P Q R + payout p x L R R := by
  unfold payout fees
  rw [Finset.sum_insert hp]
  simp_rw [Finset.sum_insert hq]
  rw [Finset.sum_add_distrib,← add_assoc]
  refine add_le_add (add_le_add (add_le_add (earn_le ..)
    (Finset.sum_le_sum fun _ _ ↦ earn_le ..)) ?_) le_rfl
  exact Finset.sum_le_sum fun T _ ↦ (earn_le p x L T Q).trans_eq (pair_symm Q T L)

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
