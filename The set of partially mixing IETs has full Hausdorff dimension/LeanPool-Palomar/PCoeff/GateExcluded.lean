module

public import PCoeff.GateEvent
public import PCoeff.GateFinite
public import PCoeff.AxisTerminal

/-! # The exceptional portion of a terminal event -/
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

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}



def excluded (p q : Rows (Fin k)) (i : Fin k) (C : List (Fin k)) (δ Q u : ℝ) :=
  Axis.strip q i (Axis.key q i C) u \ Axis.strip q i (regular p q i C δ Q) u

theorem region_meas (p : Rows (Fin k)) (i : Fin k)
    {F : Set (Joint k)} (hf : Dock.Event F) :
    MeasurableSet (Dock.region p F (readWidth i)) :=
  (adm_open _).measurableSet.inter ((event_unit _ hf).meas.inter
    (measurableSet_Ioc.preimage (read_gauge p i F).meas))

theorem excluded_meas (p : Rows (Fin k)) (L : End q i B C) (δ Q u : ℝ) :
    MeasurableSet (excluded p q i C δ Q u) :=
  (region_meas q i (Axis.key_event L u)).diff (region_meas q i (regular_event p L δ Q u))

theorem forbidden {y : Joint k} (h : y ∈ excluded p q i C δ Q u)
    (hc : Calm p (Hazard.rangeAt Q u) (Hazard.thin u) y.1) :
    ¬(Light q i C δ y.1 y.2 ∧ CleanWidths p i (speedAt u) (Hazard.thin u) y.1) :=
  fun he ↦ h.2 ⟨h.1.1,⟨⟨⟨h.1.2.1.1,he.1,he.2,hc⟩,h.1.2.1.2⟩,h.1.2.2⟩⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
