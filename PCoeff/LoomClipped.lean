module

public import PCoeff.LoomInitial

/-! # Recovering the clipped sum at the end of the branch -/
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


theorem Manifest.clipped (h : Manifest B o R) (hr : Record A B q ξ o)
    (ha : Disjoint A B) (hc : Closed A B) (hf : ∀ a b, b ≤ a → f a b = 0)
    (P : Span) (J : ℝ) :
    (∑ Q ∈ R, f (max P.lo (Q.lo-J)) (min P.hi (Q.hi-J))) =
      subtotal P J B o f (P.hi+J) +
      value ((ξ (P.hi+J)).map (cutLow P J)) (fun x ↦ f x P.hi) := by
  let g (x y : ℝ) := f (cutLow P J x) (y-J)
  have he (x) (hx : P.hi+J ≤ x) : g x (P.hi+J) = 0 := by
    unfold g
    rw [add_sub_cancel_right]
    exact hf _ _ ((le_sub_iff_add_le.mpr hx).trans (le_max_right ..))
  have hh := hr.cut_sum ha hc g _ he
  have h₁ (b : ℝ) : min (P.hi+J) b - J = min P.hi (b-J) := by
    by_cases ht : P.hi+J ≤ b
    · rw [min_eq_left ht,add_sub_cancel_right,min_eq_left (le_sub_iff_add_le.mpr ht)]
    rw [min_eq_right (le_of_not_ge ht),min_eq_right (sub_le_iff_le_add.mpr (le_of_not_ge ht))]
  simp only [g,h₁,add_sub_cancel_right] at hh
  rw [h.count (fun x y ↦ f (max P.lo (x-J)) (min P.hi (y-J)))]
  rw [value,List.map_map]
  exact hh

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
