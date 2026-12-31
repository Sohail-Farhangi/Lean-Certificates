module

public import PCoeff.DescentEscape
public import PCoeff.WheelLift

/-! # Activating the entire cycle outside a countable union of walls -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


def Free (z : Fin k → ℝ) :=
  ∀ l : List (Arrow (Fin k)), ∑ i, (product ℝ l *ᵥ z) i ≠ 0

theorem Free.back (h : Free z) (e : Arrow (Fin k)) : Free (e.matrix ℝ *ᵥ z) := by
  intro l
  rw [mulVec_mulVec]
  simpa [product_append,product] using h (l++[e])

def Live (S : Finset (Fin k)) (q : Rows (Fin k)) (z : Fin k → ℝ) :=
  Germ S q z ∧ Free z ∧ ∀ i ∈ S, 0 < Suspend.up q z i

theorem Live.wild (h : Live S q z) : Wild S z := fun l _ ↦ h.2.1 l

theorem Live.next (h : Live S q z) (hn : S.Nonempty) :
    ∃ p e, Step p e q ∧ e.side = side z ∧ Live S p (e.matrix ℝ *ᵥ z) := by
  obtain ⟨p,e,he,hs,_,hg⟩ := h.1.next hn h.wild.sum
  exact ⟨p,e,he,hs,hg,h.2.1.back e,fun i hi ↦ up_pre he hg.data.1 hs (h.2.2 _ hi)⟩

theorem Live.positive (h : Live S q z) (hi : i ∈ S) (ht : Terminal q.top i) :
    0 < ∑ o, z o := by
  by_contra hn
  exact h.1.escape ⟨i,hi⟩ h.wild h.2.2 ⟨fun hh ↦ (hn hh).elim,fun _ ↦ ⟨i,hi,ht⟩⟩

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
