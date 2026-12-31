module

public import PCoeff.FabricMake
public import PCoeff.PeakDetect

/-! # Direct comparison at an arbitrary split point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}


structure Spot (C : Channeled π) where
  w : Fin k → ℝ
  z : Fin k → ℝ
  front : w ∈ slice C.R
  rear : z ∈ source C.row C.L

namespace Spot

def sheet (X : Spot C) := make (C.room X.front X.rear).choose_spec.1
def free (X : Spot C) := Edge.Separated C.row (height C.row X.z)
def admits (X : Spot C) (t u : ℝ) := ∃ s, error X.sheet.axes s t ≤ u

theorem detect (X Y : Spot C) {H : Block C.row C.L C.R 1}
    (hw : X.w = widthMap H Y.w) (hf : X.free)
    (ht : Room.tick C.eps ≤ t) (ht' : t ≤ Room.tick C.eps * boost H X.z)
    (he : X.admits t u) (hl : u < Room.fine k C.eps) :
    test C.row C.L C.R u (H 0) Y.w X.z := by
  obtain ⟨s,hs⟩ := he
  have hz : Floor X.sheet.axes C.row (widthMap H Y.w) X.z C.eps X.sheet.put := by
    rw [← hw]; exact X.sheet.floor
  have := X.sheet.std
  have hc : Calibrated hz X.sheet.mput (height C.row X.z ⬝ᵥ widthMap H Y.w) := by
    revert hz
    rw [← hw]
    intro hz
    exact X.sheet.calibrated
  refine C.detect hc Y.front X.rear ?_ hf X.sheet.horiz X.sheet.unit ht ht' hs hl
  rw [← hw]
  exact X.sheet.covered

end Spot

end Peak.Channeled

end PMix.Fixed
