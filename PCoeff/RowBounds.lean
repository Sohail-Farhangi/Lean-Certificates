module

public import PCoeff.RowSplit

/-! # Lower and upper support of the endpoint sets -/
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


theorem SplitPair.left_cases (ht : t ∈ A) :
    (c=1 ∧ t=0) ∨ t ∈ pool T P.lo n := by
  rw [h.left,padded] at ht
  split at ht
  next he => exact (Finset.mem_insert.mp ht).imp_left (fun hv ↦ ⟨he,hv⟩)
  exact Or.inr ht

theorem SplitPair.right_cases (ht : t ∈ B) :
    (c=0 ∧ t=L) ∨ t ∈ pool T P.hi m := by
  rw [h.right,padded] at ht
  split at ht
  next he => exact (Finset.mem_insert.mp ht).imp_left (fun hv ↦ ⟨by linarith,hv⟩)
  exact Or.inr ht

theorem SplitPair.start_bounds (ht : t ∈ A) : t ∈ Ico 0 L := by
  rcases h.left_cases ht with ⟨_,rfl⟩|ht
  · exact ⟨le_rfl,h.full⟩
  exact ⟨(h.low.interior ht).1.le,(h.low.interior ht).2⟩

theorem SplitPair.stop_bounds (ht : t ∈ B) : t ∈ Ioc 0 L := by
  rcases h.right_cases ht with ⟨_,rfl⟩|ht
  · exact ⟨h.full,le_rfl⟩
  exact ⟨(h.high.interior ht).1,(h.high.interior ht).2.le⟩

theorem SplitPair.apart : Disjoint A B := by
  refine Finset.disjoint_left.mpr fun t ha hb ↦ ?_
  have ht : t ∈ Ioo 0 L := ⟨(h.stop_bounds hb).1,(h.start_bounds ha).2⟩
  rw [h.left,mem_padded ht (not_zero _)] at ha
  rw [h.right,mem_padded ht (not_length _)] at hb
  obtain ⟨i,_,hi,he⟩ := mem_pool.mp ha
  obtain ⟨j,_,hj,he'⟩ := mem_pool.mp hb
  exact h.far i hi.le j hj.le (he.trans he'.symm)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
