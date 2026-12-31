module

public import PCoeff.RowDepart
public import PCoeff.RowArrival
public import PCoeff.RowTransfer

/-! # Translation preserves the slot at each event -/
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


theorem SplitPair.translate (ht : t ∈ Ioo 0 L)
    (he : t ∈ insert P.lo A ∪ insert P.hi B) :
    expand false P A B (seats T P Q m n) t =
      expand true Q A B (seats T P Q m n) (T t) := by
  rcases Finset.mem_union.mp he with he|he
  · rw [h.left,Finset.mem_insert,mem_padded ht (not_zero _),← Finset.mem_insert,
      starts h.low.positive] at he
    obtain ⟨j,hj,rfl⟩ := he
    rw [h.low_depart hj,← Function.iterate_succ_apply' T,h.low_arrival hj]
  rw [h.right,Finset.mem_insert,mem_padded ht (not_length _),← Finset.mem_insert,
    starts h.high.positive] at he
  obtain ⟨j,hj,rfl⟩ := he
  rw [h.high_depart hj,← Function.iterate_succ_apply' T,h.high_arrival hj]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
