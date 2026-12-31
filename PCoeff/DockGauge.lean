module

public import PCoeff.DockCone

/-! # Using the entrance width as the gauge on a port -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}


namespace Port
def anchor (d : Port r A J p) :=
  Shell.along ((breadth k).comp (Matrix.toLin' (product ℝ d.start)))

theorem anchor_shift (d : Port r A J p) (a : Space k × Space k) :
    d.anchor (shift d.start a) = breadth k a.1 := by
  change breadth k (product ℝ d.start *ᵥ undo d.start a.1) = breadth k _
  rw [cancel d.left]

theorem anchor_gauge (d : Port r A J p) (C : Return.Cut r A J) :
    Shell.Gauge (d.cell ∩ F) d.anchor := by
  let _ := C.ne
  apply Shell.along_gauge
  intro a ha
  have hh := (marked_walk C.left C.right d.gap.property.1).raw_pos (d.origin ha.1.1)
  exact Finset.sum_pos (fun i _ ↦ hh i) Finset.univ_nonempty

theorem strip_meas (d : Port r A J p) (C : Return.Cut r A J) (hf : Event F) :
    MeasurableSet (Shell.strip (d.cell ∩ unit p F) d.anchor) := by
  apply Shell.strip_meas _ (d.anchor_gauge C)
  exact ⟨(d.stable C).meas.inter (event_unit p hf).meas,fun t ht _ ha ↦
    ⟨(d.stable C).inv _ ht ha.1,(event_unit p hf).inv _ ht ha.2⟩⟩

end Port

end Dock
end PMix.Fixed
