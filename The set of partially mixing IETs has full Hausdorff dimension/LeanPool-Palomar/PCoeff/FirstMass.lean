module

public import PCoeff.ProcessLocal
public import PCoeff.MarkLimit

/-! # From finite windows to the true stationary hit probability -/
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

variable (H : Detector r A J) {u ρ κ : ℝ}


def firstMass (u : ℝ) :=
  (pairedLaw r A J).real {e | (window C hs H u).hit (decode r A J e) 0}

include C hs hc in
theorem mark_same (u : ℝ) (j i : ℕ) :
    (tapeLaw r A J).real (mark (window C hs H u) j i) =
      (pairedLaw r A J).real (decode r A J ⁻¹' mark (window C hs H u) j 0) := by
  let E := {w | (window C hs H u).possible j w}
  change (tapeLaw r A J).real (event ((i:ℤ)-j) E) =
    (pairedLaw r A J).real (decode r A J ⁻¹' event ((↑(0:ℕ):ℤ)-j) E)
  rw [shift_blocks C hs hc _ ((↑(0:ℕ):ℤ)-j),tapeLaw,measureReal_def,
    Measure.map_apply (decode_meas C hs hc) (meas_event _ _)]
  rfl

include C hs hc in
theorem ambig_same (u : ℝ) (j : ℕ) :
    (tapeLaw r A J).real (ambig (window C hs H u) j 0) =
      (pairedLaw r A J).real (decode r A J ⁻¹' ambig (window C hs H u) j 0) := by
  have he : MeasurableSet (ambig (window C hs H u) j 0) :=
    meas_event ((↑(0:ℕ):ℤ)-j) ((window C hs H u).bad j)
  rw [tapeLaw,measureReal_def,Measure.map_apply (decode_meas C hs hc) he]
  rfl

end Return

end PMix.Fixed
