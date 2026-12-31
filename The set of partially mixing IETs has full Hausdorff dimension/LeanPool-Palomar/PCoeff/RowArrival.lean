module

public import PCoeff.RowExpand

/-! # Slot numbers in the extended arrival list -/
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


theorem SplitPair.low_arrival (hj : j < n) :
    expand true Q A B (seats T P Q m n) (T^[j+1] P.lo) =
      ticket T Q P.lo n j := by
  rw [ticket_step T Q P.lo hj]
  rcases (show j+1 ≤ n from hj).eq_or_lt with he|he
  · rw [he,ticket_last,h.low.last,SplitPair.after_end (Or.inl rfl),low_end,zero_add]
  rw [h.after_inner (h.low_mem (Nat.succ_pos j) he),h.open_at (Nat.succ_pos j) he]

theorem SplitPair.high_arrival (hj : j < m) :
    expand true Q A B (seats T P Q m n) (T^[j+1] P.hi) =
      ticket T Q P.hi m j - 1 := by
  rw [ticket_step T Q P.hi hj]
  rcases (show j+1 ≤ m from hj).eq_or_lt with he|he
  · rw [he,ticket_last,h.high.last,SplitPair.after_end (Or.inr rfl),high_end,zero_add,sub_self]
  rw [h.after_inner (h.high_mem (Nat.succ_pos j) he),h.shut_at (Nat.succ_pos j) he]
  ring

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
