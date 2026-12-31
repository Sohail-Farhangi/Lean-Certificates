module

public import PCoeff.RowSeats
public import PCoeff.RowFresh

/-! # Elementary formulae for the two extended lists -/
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
variable {j o : ℕ} {g v : Fin k → ℝ} {e : ℝ}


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

namespace RowArc

variable (h : SplitPair T P Q m n L c A B)
include h


omit h in
theorem SplitPair.before_start (ht : t = P.lo ∨ t = P.hi) :
    expand false P A B (seats T P Q m n) t = load A B t := by
  rw [expand,ite_eq_left ht]; rfl

theorem SplitPair.before_inner (ht : t ∈ A ∪ B) :
    expand false P A B (seats T P Q m n) t = seats T P Q m n t := by
  rw [expand,ite_eq_right (not_or.mpr (h.initial.out ht)),drift,ite_eq_right (by decide),add_zero]

omit h in
theorem SplitPair.after_end (ht : t = Q.lo ∨ t = Q.hi) :
    expand true Q A B (seats T P Q m n) t = 0 := by
  rw [expand,ite_eq_left ht]; rfl

theorem SplitPair.after_inner (ht : t ∈ A ∪ B) :
    expand true Q A B (seats T P Q m n) t = seats T P Q m n t +
      band Q.hi (Q.hi-Q.lo) t := by
  rw [expand,ite_eq_right (not_or.mpr (h.final.out ht)),drift,ite_eq_left rfl]

theorem SplitPair.low_mem (hj : 0 < j) (hj' : j < n) : T^[j] P.lo ∈ A ∪ B := by
  refine Finset.mem_union_left _ ?_
  rw [h.left,mem_padded (h.low.room _ hj'.le) (not_zero _)]
  exact mem_pool.mpr ⟨j,hj,hj',rfl⟩

theorem SplitPair.high_mem (hj : 0 < j) (hj' : j < m) : T^[j] P.hi ∈ A ∪ B := by
  refine Finset.mem_union_right _ ?_
  rw [h.right,mem_padded (h.high.room _ hj'.le) (not_length _)]
  exact mem_pool.mpr ⟨j,hj,hj',rfl⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
