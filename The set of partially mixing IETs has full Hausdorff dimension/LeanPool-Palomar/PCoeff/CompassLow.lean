module

public import PCoeff.CompassCancel

/-! # The negative contribution at the central reflection -/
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


theorem payout_low (h₀ : ¬ Ahead p x 0) (L : ℝ) (R : Finset Span) :
    payout p x L R R ≤ -layers R (L/2) := by
  have h (P) (hp : P ∈ R) :
      ∑ Q ∈ R, (earn p x L P Q + earn p x L Q P) ≤
        -(2*(if P.live (L/2) then (1:ℝ) else 0)) := by
    simpa only [Finset.sum_ite_eq',ite_eq_left hp] using
      (Finset.sum_le_sum (s:=R) (fun Q _ ↦ mirror_earn h₀ L P Q))
  have hh := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at hh
  rw [Finset.sum_comm (s:=R) (t:=R) (f:=fun P Q ↦ earn p x L Q P)] at hh
  unfold payout layers
  linarith only [hh]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
