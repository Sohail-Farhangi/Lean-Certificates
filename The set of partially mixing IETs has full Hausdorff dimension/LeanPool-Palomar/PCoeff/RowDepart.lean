module

public import PCoeff.RowExpand
public import PCoeff.RowDepth

/-! # Slot numbers in the extended departure list -/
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


theorem SplitPair.low_depart (hj : j < n) :
    expand false P A B (seats T P Q m n) (T^[j] P.lo) =
      ticket T Q P.lo n j := by
  rcases Nat.eq_zero_or_pos j with rfl|hh
  · have hv := h.low.first_room
    rw [Function.iterate_zero_apply,SplitPair.before_start (Or.inl rfl),
      h.at_cut ⟨hv.1,hv.2.le⟩,start_eq h.cost.lo,low_end,sub_zero]
  rw [h.before_inner (h.low_mem hh hj),h.open_at hh hj]

theorem SplitPair.high_depart (hj : j < m) :
    expand false P A B (seats T P Q m n) (T^[j] P.hi) =
      ticket T Q P.hi m j - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl|hh
  · have hv := h.high.first_room
    rw [Function.iterate_zero_apply,SplitPair.before_start (Or.inr rfl),
      h.at_cut ⟨hv.1,hv.2.le⟩,start_eq h.cost.hi,high_end]
  rw [h.before_inner (h.high_mem hh hj),h.shut_at hh hj]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
