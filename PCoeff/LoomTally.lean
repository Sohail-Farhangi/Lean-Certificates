module

public import PCoeff.LoomOrigin
public import PCoeff.LoomManifest

/-! # Counting the endpoints in the output intervals -/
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


theorem Manifest.lows (h : Manifest B o R) (hr : Record A B q ξ o)
    (ha : Disjoint A B) (hc : Closed A B) (t : ℝ) :
    ∑ r ∈ R, probe t r.lo = tally A t := by
  rw [h.count (fun a _ ↦ probe t a),hr.origins ha hc (probe t)]
  rfl

theorem Manifest.highs (h : Manifest B o R) (t : ℝ) :
    ∑ r ∈ R, probe t r.hi = tally B t :=
  h.count (fun _ b ↦ probe t b)

theorem Manifest.start (h : Manifest B o R) (hr : Record A B q ξ o)
    (ha : Disjoint A B) (hc : Closed A B) (hp : P ∈ R) : P.lo ∈ A := by
  obtain ⟨hb,he⟩ := h.ends P hp
  rw [← he]
  exact hr.origin_mem ha hc hb

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
