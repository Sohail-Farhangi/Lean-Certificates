module

public import PCoeff.RowDepth

/-! # The endpoint lists have equal cardinalities -/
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


theorem SplitPair.closed : Closed A B := by
  have hl : L < L+1 := lt_add_one _
  have ht (a b : ℝ) (j : ℕ) (hv : Arc T a b L j) :
      coreRank T j a (L+1) = (j:ℝ)-1 := by
    have he (i) (hi : i ∈ Finset.range j) : probe (L+1) (T^[i] a) = 1 :=
      ite_eq_left ((hv.room i (Finset.mem_range.mp hi).le).2.trans hl)
    rw [coreRank,probe,ite_eq_left (hv.first_room.2.trans hl),rank,
      Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  refine ⟨L+1,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ha|hb
    · exact (h.start_bounds ha).2.trans hl
    exact (h.stop_bounds hb).2.trans_lt hl
  rw [load,h.low_count (h.full.trans hl),h.right,h.high.padded_count (not_length _) h.bits,
    probe,ite_eq_left hl,ht _ _ _ h.low,ht _ _ _ h.high]
  linarith only [h.cost.gap]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
