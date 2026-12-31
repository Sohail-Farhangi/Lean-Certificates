module

public import PCoeff.LoomSplice

/-! # Finite sums over a strict partialSum of the event set -/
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


def partialSum (A : Finset ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ x ∈ A, if x < t then f x else 0

def tally (A : Finset ℝ) (t : ℝ) := partialSum A (fun _ ↦ 1) t

def load (A B : Finset ℝ) (t : ℝ) := tally A t - tally B t

def Gap (A : Finset ℝ) (t u : ℝ) :=
  ∀ z ∈ A, t < z → u ≤ z

theorem prefix_insert (ht : t ∉ A) (f : ℝ → ℝ) (s : ℝ) :
    partialSum (insert t A) f s = (if t < s then f t else 0) + partialSum A f s :=
  Finset.sum_insert ht

theorem Gap.subset (h : Gap B t u) (hs : A ⊆ B) : Gap A t u :=
  fun x hx ↦ h x (hs hx)

theorem prefix_step (h : Gap A t u) (ht : t < u) (f : ℝ → ℝ) :
    partialSum A f u = partialSum A f t + if t ∈ A then f t else 0 := by
  rw [partialSum,partialSum,← Finset.sum_ite_eq' A t f,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rcases lt_trichotomy x t with he|he|he
  · simp [he,he.trans ht,he.ne]
  · subst x; simp [ht]
  simp [he.not_gt,he.ne',(h x hx he).not_gt]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
