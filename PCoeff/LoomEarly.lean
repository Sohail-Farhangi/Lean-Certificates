module

public import PCoeff.LoomTipGap
public import PCoeff.LoomFresh

/-! # The list of origins remains strictly below its cut -/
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

variable {w : Bool}


theorem grow_early (h : Record A B q ξ o) (w : Bool) (P : Span) (t : ℝ) :
    ∀ x ∈ grow w P ξ t, x < t := by
  intro x hx
  rw [grow,addTip] at hx
  split at hx
  next ht =>
    rcases ((tip_splice w P.lo (ξ t)).mem x).mp hx with rfl|hx
    · exact ht.1
    exact h.early t x hx
  exact h.early t x hx

theorem stretch_lt (h : Record A B q ξ o) (P : Span) (t : ℝ) (ht : t ∈ insert P.hi B) :
    stretch P o t < t := by
  rw [stretch]
  split
  next he => rw [he]; exact P.lt
  next hn => exact h.smaller t ((Finset.mem_insert.mp ht).resolve_left hn)

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
