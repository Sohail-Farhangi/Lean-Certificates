module

public import PCoeff.LoomSync

/-! # Accumulated weight of the intervals already closed in a branch -/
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

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

variable {f : ℝ → ℝ → ℝ}


def cutLow (P : Span) (J x : ℝ) := max P.lo (x-J)

def subtotal (P : Span) (J : ℝ) (B : Finset ℝ) (o : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (u : ℝ) :=
  partialSum B (fun b ↦ f (cutLow P J (o b)) (b-J)) u

theorem empty_sub (hf : ∀ a b, b ≤ a → f a b = 0) (hg : Gap B (P.lo+J) u)
    (o : ℝ → ℝ) : subtotal P J B o f u = 0 := by
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  by_cases h : b < u
  · have ht : b ≤ P.lo+J := le_of_not_gt fun he ↦ h.not_ge (hg b hb he)
    rw [ite_eq_left h]
    exact hf _ _ ((sub_le_iff_le_add.mpr ht).trans (le_max_left ..))
  exact ite_eq_right h

theorem subtotal_step (hg : Gap B t u) (ht : t < u)
    (P : Span) (J : ℝ) (o : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    subtotal P J B o f u = subtotal P J B o f t +
      if t ∈ B then f (cutLow P J (o t)) (t-J) else 0 :=
  prefix_step hg ht _

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
