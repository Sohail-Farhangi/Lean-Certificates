module

public import PCoeff.LoomSubtotal
public import PCoeff.LoomAfter

/-! # The two clipped lists agree on the initial gap -/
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


def SameAt (P : Span) (J : ℝ) (B G : Finset ℝ) (o o' : ℝ → ℝ) (ξ η : ℝ → List ℝ)
    (f : ℝ → ℝ → ℝ) (t : ℝ) :=
  (ξ t).map (cutLow P 0) = (η (t+J)).map (cutLow P J) ∧
  subtotal P 0 B o f t = subtotal P J G o' f (t+J)

theorem Sync.initial (h : Sync P J A B F G q q') (h₁ : Record A B q ξ o)
    (h₂ : Record F G q' η o') (hf : ∀ a b, b ≤ a → f a b = 0)
    (hu : u ∈ Ioc P.lo P.hi) (hg : Gap (A ∪ B) P.lo u) :
    SameAt P J B G o o' ξ η f u := by
  have hg' := h.gap le_rfl hu.2 hg
  have hl : (ξ u).length = (η (u+J)).length := by
    exact_mod_cast (h₁.size u).trans ((h.size u hu).trans (h₂.size _).symm)
  constructor
  · rw [repeated _ (X:=ξ u) (a:=P.lo),repeated _ (X:=η (u+J)) (a:=P.lo),hl]
    · intro a ha
      exact max_eq_left (sub_le_iff_le_add.mpr (h₂.after (by linarith only [hu.1] : P.lo+J < u+J) hg' a ha))
    intro a ha
    rw [cutLow,sub_zero,max_eq_left (h₁.after hu.1 hg a ha)]
  have hg₀ : Gap B (P.lo+0) u := by
    rw [add_zero]
    exact hg.subset Finset.subset_union_right
  rw [empty_sub hf hg₀,empty_sub hf (hg'.subset Finset.subset_union_right)]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
