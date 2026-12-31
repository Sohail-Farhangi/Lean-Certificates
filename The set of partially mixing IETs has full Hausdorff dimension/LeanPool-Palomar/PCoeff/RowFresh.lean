module

public import PCoeff.RowBounds

/-! # The four outer points are not interior events -/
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


theorem SplitPair.no_low (hj : j=0 ∨ j=n) : T^[j] P.lo ∉ A ∪ B := by
  have ht := h.low.room j (by omega)
  rw [Finset.mem_union,h.left,h.right,mem_padded ht (not_zero _),mem_padded ht (not_length _)]
  rintro (ha|hb)
  · rcases hj with rfl|rfl
    · exact h.low.pool_free.1 ha
    rw [h.low.last] at ha
    exact h.low.pool_free.2 ha
  obtain ⟨i,_,hi,he⟩ := mem_pool.mp hb
  exact h.far j (by omega) i hi.le he.symm

theorem SplitPair.no_high (hj : j=0 ∨ j=m) : T^[j] P.hi ∉ A ∪ B := by
  have ht := h.high.room j (by omega)
  rw [Finset.mem_union,h.left,h.right,mem_padded ht (not_zero _),mem_padded ht (not_length _)]
  rintro (ha|hb)
  · obtain ⟨i,_,hi,he⟩ := mem_pool.mp ha
    exact h.far i hi.le j (by omega) he
  rcases hj with rfl|rfl
  · exact h.high.pool_free.1 hb
  rw [h.high.last] at hb
  exact h.high.pool_free.2 hb

theorem SplitPair.initial : Fresh P A B :=
  ⟨h.no_low (j:=0) (Or.inl rfl),h.no_high (j:=0) (Or.inl rfl)⟩

theorem SplitPair.final : Fresh Q A B := by
  constructor
  · rw [← h.low.last]
    exact h.no_low (Or.inr rfl)
  rw [← h.high.last]
  exact h.no_high (Or.inr rfl)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
