module

public import PCoeff.GleamSignal
public import PCoeff.MirrorStart
public import PCoeff.MirrorCost

/-! # Faces of an oriented chart and their suspension coordinates -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}


def face (β : Bool) (p : Rows (Fin k)) := if β then Shape.turn p else p

def direct (β : Bool) (z : Fin k → ℝ) := if β then -z else z

def trace (β : Bool) (l : List (Arrow (Fin k))) := if β then l.map Mirror.change else l

theorem face_walk (β : Bool) (h : Walk p l q) :
    Walk (face β p) (trace β l) (face β q) := by
  cases β
  · exact h
  exact Mirror.walk h

theorem face_valid (β : Bool) (hp : p.Valid) : (face β p).Valid := by
  cases β
  · exact hp
  exact valid_turn hp

theorem trace_matrix (β : Bool) (l : List (Arrow (Fin k))) :
    product ℝ (trace β l) = product ℝ l := by
  cases β
  · rfl
  exact Mirror.mat l

theorem trace_widths (β : Bool) (h : Walk p l q) (hw : Widths l x X) :
    Widths (trace β l) x X := by
  cases β
  · exact hw
  exact Mirror.widths h hw

theorem face_cone (β : Bool) (hz : z ∈ cone p) : direct β z ∈ cone (face β p) := by
  cases β
  · exact hz
  exact ⟨by rw [show face true p = Shape.turn p from rfl,show direct true z = -z from rfl,
    Mirror.upper]; exact hz.2,by change ∀ i, 0 ≤ dn (Shape.turn p) (-z) i; rw [Mirror.lower]; exact hz.1⟩

theorem face_inside (β : Bool) (hz : z ∈ interior (cone p)) :
    direct β z ∈ interior (cone (face β p)) := by
  cases β
  · exact hz
  have hh : IsOpen ((fun x : Fin k → ℝ ↦ -x) ⁻¹' interior (cone p)) :=
    isOpen_interior.preimage continuous_neg
  have ht : (fun x : Fin k → ℝ ↦ -x) ⁻¹' interior (cone p) ⊆ cone (Shape.turn p) := by
    intro x hx
    have he := face_cone true (interior_subset (show -x ∈ interior (cone p) from hx))
    simpa only [direct,face,↓reduceIte,neg_neg] using he
  exact interior_maximal ht hh (show -(-z) ∈ interior (cone p) by simpa)

end Strand

end Hinge

end Prism
end PMix.Fixed
