module

public import PCoeff.GateLight
public import PCoeff.GateScale
public import PCoeff.GateClean

/-! # The lower signal is a Kac event -/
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


theorem regular_event (p : Rows (Fin k)) (he : End q w B C) (δ Q u : ℝ) :
    Dock.Event (regular p q w C δ Q u) := by
  have hl := light_event q w C δ
  have hk := Axis.key_event he u
  constructor
  · exact hk.meas.inter (hl.meas.inter
      (((clean_meas p w (speedAt u) (Hazard.thin u)).preimage measurable_fst).inter
        ((calm_meas p (Hazard.rangeAt Q u) (Hazard.thin u)).preimage measurable_fst)))
  intro x z s t hs ht
  refine and_congr (hk.scale s t hs ht) (and_congr (hl.scale s t hs ht) ?_)
  exact and_congr (clean_scale hs) (calm_scale hs)

theorem Site.event_lower (h : Site p) (δ Q u : ℝ) : Dock.Event (h.lower δ Q u) :=
  event_oriented _ (regular_event _ h.layout _ _ _)

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
