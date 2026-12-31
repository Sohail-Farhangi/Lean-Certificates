module

public import PCoeff.LoomInitial

/-! # The same list change occurs at translated cuts -/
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

variable {f : ℝ → ℝ → ℝ}


theorem Sync.advance (h : Sync P J A B F G q q') (h₁ : Record A B q ξ o)
    (h₂ : Record F G q' η o') (ht : t ∈ Ioo P.lo P.hi) (hs : t < u)
    (hu : u ≤ P.hi) (hg : Gap (A ∪ B) t u)
    (hx : (ξ t).map (cutLow P 0) = (η (t+J)).map (cutLow P J)) :
    (ξ u).map (cutLow P 0) = (η (u+J)).map (cutLow P J) ∧
      (t ∈ B → cutLow P 0 (o t) = cutLow P J (o' (t+J))) := by
  have hg' := h.gap ht.1.le hu hg
  have hs' : t+J < u+J := by linarith only [hs]
  by_cases hb : t ∈ B
  · have hd := (h₁.pop t u hs hg hb).map (cutLow P 0)
    have hd' := (h₂.pop _ _ hs' hg' ((h.last _ ht).mp hb)).map (cutLow P J)
    rw [hx,h.index _ ht (Finset.mem_union_right _ hb)] at hd
    exact ⟨(hd.pop hd').2,fun _ ↦ (hd.pop hd').1⟩
  refine ⟨?_,fun h ↦ (hb h).elim⟩
  by_cases ha : t ∈ A
  · have hd := (h₁.push t u hs hg ha).map (cutLow P 0)
    have hd' := (h₂.push _ _ hs' hg' ((h.first _ ht).mp ha)).map (cutLow P J)
    have he : cutLow P 0 t = cutLow P J (t+J) := by
      rw [cutLow,cutLow,sub_zero,add_sub_cancel_right]
    rw [hx,he,h.index _ ht (Finset.mem_union_left _ ha)] at hd
    exact hd.put hd'
  rw [← h₁.wait t u hs hg ha hb,← h₂.wait _ _ hs' hg' (mt (h.first _ ht).mpr ha)
    (mt (h.last _ ht).mpr hb)]
  exact hx

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
