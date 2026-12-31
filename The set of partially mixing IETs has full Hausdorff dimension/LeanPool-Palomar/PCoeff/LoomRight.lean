module

public import PCoeff.LoomAdvance

/-! # Transport to the right endpoint by induction over the gaps -/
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


theorem Sync.right (h : Sync P J A B F G q q') (h₁ : Record A B q ξ o)
    (h₂ : Record F G q' η o') (hf : ∀ a b, b ≤ a → f a b = 0) :
    SameAt P J B G o o' ξ η f P.hi := by
  obtain ⟨r,hr,hg⟩ := short_gap (A ∪ B) P
  apply walk (A ∪ B) _ hr.2 (h.initial h₁ h₂ hf hr hg)
  intro t u ht hs hu hv h₀
  have hh : t ∈ Ioo P.lo P.hi := ⟨hr.1.trans_le ht,hs.trans_le hu⟩
  obtain ⟨hl,hk⟩ := h.advance h₁ h₂ hh hs hu hv h₀.1
  refine ⟨hl,?_⟩
  change Gap (A ∪ B) t u at hv
  have hv' := h.gap hh.1.le hu hv
  rw [subtotal_step (hv.subset Finset.subset_union_right) hs,
    subtotal_step (hv'.subset Finset.subset_union_right) (by linarith : t+J < u+J),
    h₀.2,sub_zero,add_sub_cancel_right]
  by_cases hb : t ∈ B
  · rw [hk hb,ite_eq_left hb,ite_eq_left ((h.last t hh).mp hb)]
  rw [ite_eq_right hb,ite_eq_right (mt (h.last t hh).mpr hb)]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
