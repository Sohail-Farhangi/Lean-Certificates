module

public import PCoeff.GateEnds
public import PCoeff.GateLimit
public import PCoeff.HazardDecay

/-! # Regular terminal signals with separated width scales -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}


def speedAt (u : ℝ) := u * Hinge.size u

def CleanWidths (p : Rows (Fin k)) (w : Fin k) (b δ : ℝ) (x : Fin k → ℝ) :=
  (∀ i, i ≠ w → x i < x w) ∧
  (∀ o, o ≠ w → ∀ i, b*x o < x i) ∧
  (∀ o, o ≠ w → Uncrowded p x (b*x o)) ∧
  ∃ S : Finset (Fin k), Pinched x w S δ b

def Calm (p : Rows (Fin k)) (D δ : ℝ) (x : Fin k → ℝ) :=
  ∀ r : Charts p, ∀ σ i j, x ∉ Hazard.Span.alarm (diff r.val σ i j) p D δ

def Light (q : Rows (Fin k)) (w : Fin k) (C : List (Fin k)) (δ : ℝ)
    (x z : Fin k → ℝ) :=
  0 < ∑ j, z j ∧ spanLen C x ≤ δ * x w ∧
    ∀ i, i ≠ w → total q z * x i ≤ δ * (height q z w * x w)

def regular (p q : Rows (Fin k)) (w : Fin k) (C : List (Fin k)) (δ Q u : ℝ) :=
  {a : Joint k | a ∈ Axis.key q w C u ∧ Light q w C δ a.1 a.2 ∧
    CleanWidths p w (speedAt u) (Hazard.thin u) a.1 ∧
    Calm p (Hazard.rangeAt Q u) (Hazard.thin u) a.1}

namespace Site
variable (h : Site p)

def lower (δ Q u : ℝ) :=
  reorient h.side ⁻¹' regular h.chart.val (face h.side h.chart.val) h.w h.after δ Q u

theorem lower_sub (δ Q u : ℝ) : h.lower δ Q u ⊆ h.zone u := fun _ ha ↦ ha.1

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
