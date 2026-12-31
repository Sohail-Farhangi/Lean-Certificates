module

public import PCoeff.CompassEarn
public import PCoeff.CompassSign

/-! # Cancellation under reflection across the whole base -/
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


def layers (R : Finset Span) (t : ℝ) := ∑ P ∈ R, if P.live t then (1:ℝ) else 0

theorem mirror_earn (h₀ : ¬ Ahead p x 0) (L : ℝ) (P Q : Span) :
    earn p x L P Q + earn p x L Q P ≤
      if Q = P then -(2*(if P.live (L/2) then (1:ℝ) else 0)) else 0 := by
  by_cases he : Q = P
  · subst Q
    rw [ite_eq_left rfl,earn,Span.center,wind_global h₀ (Span.diagonal P L)]
    split <;> norm_num
  rw [ite_eq_right he,earn,earn]
  by_cases h : P.meets Q L
  · rw [ite_eq_left h,ite_eq_left h.swap,Span.mid_swap P Q]
    exact mirror_low h₀ L _
  rw [ite_eq_right h,ite_eq_right (fun hh ↦ h (Span.meets.swap hh) : ¬ Q.meets P L)]
  norm_num

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
