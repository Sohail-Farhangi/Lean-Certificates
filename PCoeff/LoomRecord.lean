module

public import PCoeff.LoomPrefix
public import PCoeff.LoomSlot
public import PCoeff.LoomWalk
public import PCoeff.LoomUnique

/-! # Opening times, closing times, and the allowed slots -/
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


structure Legal (A B : Finset ℝ) (q : ℝ → ℝ) : Prop where
  apart : Disjoint A B
  start : ∀ t ∈ A, Slot (q t) ∧ q t ≤ load A B t
  stop : ∀ t ∈ B, Slot (q t) ∧ q t < load A B t

structure Record (A B : Finset ℝ) (q : ℝ → ℝ) (ξ : ℝ → List ℝ) (o : ℝ → ℝ) : Prop where
  size : ∀ t, ((ξ t).length:ℝ) = load A B t
  early : ∀ t, ∀ a ∈ ξ t, a < t
  smaller : ∀ t ∈ B, o t < t
  wait : ∀ t u, t < u → Gap (A ∪ B) t u → t ∉ A → t ∉ B → ξ t = ξ u
  push : ∀ t u, t < u → Gap (A ∪ B) t u → t ∈ A → Splice (q t) t (ξ t) (ξ u)
  pop : ∀ t u, t < u → Gap (A ∪ B) t u → t ∈ B → Splice (q t) (o t) (ξ u) (ξ t)

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
