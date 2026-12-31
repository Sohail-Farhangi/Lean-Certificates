module

public import PCoeff.RowSlots
public import PCoeff.RowSeats
public import PCoeff.RowDepth

/-! # Legality of every insertion and deletion index -/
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

variable (h : SplitPair (p.iet x) P Q m n L c A B) (hl : Link p x P Q m n)
include h hl


theorem SplitPair.legal (he : L = ∑ i, x i) :
    Legal A B (seats (p.iet x) P Q m n) := by
  refine ⟨h.apart,?_,?_⟩
  · intro t ht
    rcases h.left_cases ht with ⟨_,rfl⟩|ht
    · rw [h.external (not_zero _),h.at_zero]
      exact ⟨slot_zero,le_rfl⟩
    obtain ⟨j,hj,hj',rfl⟩ := mem_pool.mp ht
    have hh := h.low.room j hj'.le
    rw [h.open_at hj hj',h.at_cut ⟨hh.1,hh.2.le⟩]
    exact ⟨slot_open ..,capacity hl hl.lo h.cost.lo hj hj'.le⟩
  intro t ht
  rcases h.right_cases ht with ⟨hc,rfl⟩|ht
  · have hf := hl.full
    rw [← he] at hf
    rw [h.external (not_length _),h.at_cut ⟨h.full,le_rfl⟩,stock,hf,h.cost.other,hc,sub_zero]
    exact ⟨slot_zero,zero_lt_one⟩
  obtain ⟨j,hj,hj',rfl⟩ := mem_pool.mp ht
  have hh := h.high.room j hj'.le
  rw [h.shut_at hj hj',h.at_cut ⟨hh.1,hh.2.le⟩]
  exact ⟨slot_shut h.high.last hj',(sub_lt_self _ zero_lt_one).trans_le
    (capacity hl hl.hi h.cost.hi hj hj'.le)⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
