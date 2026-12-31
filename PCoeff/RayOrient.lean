module

public import PCoeff.RayAnchor
public import PCoeff.GleamIsolate

/-! # Reversing orientation preserves the section measure -/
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


def reorient (β : Bool) (y : Joint k) : Joint k := (y.1,direct β y.2)

theorem oriented (β : Bool) :
    MeasurePreserving (reorient (k:=k) β) volume volume := by
  cases β
  · exact MeasurePreserving.id _
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

theorem event_oriented (β : Bool) {F : Set (Joint k)} (hf : Dock.Event F) :
    Dock.Event (reorient β ⁻¹' F) := by
  refine ⟨hf.meas.preimage (oriented β).measurable,?_⟩
  intro x z s t hs ht
  have h : direct β (t • z) = t • direct β z := by cases β <;> simp [direct]
  change ((s • x,direct β (t • z)) ∈ F ↔ (x,direct β z) ∈ F)
  rw [h,hf.scale s t hs ht]

theorem face_height (β : Bool) (p : Rows (Fin k)) (z : Fin k → ℝ) :
    height (face β p) (direct β z) = height p z := by
  cases β
  · rfl
  exact Mirror.vertical p z

open Sector

theorem face_pair (β : Bool) (p : Rows (Fin k)) (x z : Fin k → ℝ) :
    pairing (row (face β p)) x (direct β z) = pairing (row p) x z := by
  change height (face β p) (direct β z) ⬝ᵥ x = height p z ⬝ᵥ x
  rw [face_height]

theorem inside_oriented (β : Bool) :
    direct β z ∈ interior (cone (face β p)) ↔ z ∈ interior (cone p) := by
  refine ⟨fun h ↦ ?_,face_inside β⟩
  have ht := face_inside β h
  cases β
  · exact ht
  have he : Shape.turn (Shape.turn p) = p := rfl
  simpa only [he,direct,face,↓reduceIte,neg_neg] using ht

end Strand

end Hinge

end Prism
end PMix.Fixed
