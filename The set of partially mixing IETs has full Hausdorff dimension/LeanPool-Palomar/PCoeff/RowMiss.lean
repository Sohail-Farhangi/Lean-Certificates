module

public import PCoeff.RowClosed
public import PCoeff.RowDepth
public import PCoeff.RowStarts

/-! # Avoiding the finitely many reflection centers -/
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


theorem SplitPair.avoids (ht : t ∈ Ioo 0 L) (hn : ∀ j < m, T^[j] P.hi ≠ t) :
    t ∉ insert P.hi B := by
  rw [h.right,Finset.mem_insert,mem_padded ht (not_length _),← Finset.mem_insert,
    starts h.high.positive]
  rintro ⟨j,hj,he⟩
  exact hn j hj he

theorem SplitPair.misses (hn : ∀ j < m, T^[j] P.hi ≠ L/2) :
    L/2 ∉ B := by
  have ht : L/2 ∈ Ioo 0 L := by constructor <;> linarith only [h.full]
  exact fun hb ↦ h.avoids ht hn (Finset.mem_insert_of_mem hb)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
