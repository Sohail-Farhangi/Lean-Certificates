module

public import PCoeff.BlurRate

/-! # Integrating conditional distortion over an arbitrary part of a tile -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}


def refValue (r : Rows (Fin k)) (A : List (Arrow (Fin k))) (z : Space k)
    (V : Set (Space k)) := fraction (inletLaw r A) (Sector.weight (row r) z) V

include C M hs in
theorem reference_gap (hx : x ∈ tile w) (hz : z ∈ tile w)
    (hv : V ⊆ inlet r A) (hm : MeasurableSet V) :
    |(∫ y, Sector.weight (row r) x y ∂rays (total r) V) -
      refValue r A z V * (∫ y, Sector.weight (row r) x y ∂inletLaw r A)| ≤
      2*blur C M n * (∫ y, Sector.weight (row r) x y ∂inletLaw r A) := by
  let _ : IsFiniteMeasure (inletLaw r A) := (inlet_patch C hs).small
  have hh : 0 < (inletLaw r A).real Set.univ :=
    ENNReal.toReal_pos (inlet_pos C hs).ne' (measure_ne_top _ _)
  have h₁ := C.contained w hx
  have h₂ := C.contained w hz
  rw [← rays_sub _ hv hm]
  exact probability_gap hh (inlet_int C hs h₁) (inlet_int C hs h₂) (inlet_floor C hs h₁)
    (inlet_floor C hs h₂) (blur_nonneg C M _) (inlet_gap C M hs hx hz) V

end Return

end PMix.Fixed
