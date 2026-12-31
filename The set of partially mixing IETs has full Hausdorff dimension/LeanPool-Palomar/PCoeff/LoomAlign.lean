module

public import PCoeff.LoomRight
public import PCoeff.LoomClipped

/-! # Translated slot data imply alignment of clipped intervals -/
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


theorem Sync.align (h : Sync P J A B F G q q') (h₁ : Record A B q ξ o)
    (h₂ : Record F G q' η o') (ha : Disjoint A B) (hf : Disjoint F G)
    (hc : Closed A B) (hd : Closed F G) (hD : Manifest B o D) (hE : Manifest G o' E) :
    Align P J D E := by
  intro f hzero
  obtain ⟨hl,hs⟩ := h.right h₁ h₂ hzero
  have he := hD.clipped h₁ ha hc hzero P 0
  simp only [sub_zero,add_zero] at he
  rw [he,hE.clipped h₂ hf hd hzero P J,hl,hs]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
