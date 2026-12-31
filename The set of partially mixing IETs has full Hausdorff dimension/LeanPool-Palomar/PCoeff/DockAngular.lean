module

public import PCoeff.DockCone
public import PCoeff.DockWidth

/-! # Passing an event between raw and angular coordinates -/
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


theorem Port.raw_event (d : Port r A J p) (hf : Event F)
    (hx : 0 < breadth k x) (hz : 0 < total r z) :
    (dir (breadth k) x,unitVec r z) ∈ d.event F ↔ (x,z) ∈ d.event F := by
  apply and_congr (raw_dir hx)
  change (undo d.start ((breadth k x)⁻¹ • x),undo d.start ((total r z)⁻¹ • z)) ∈ F ↔ _
  rw [map_smul,map_smul]
  exact hf.scale _ _ (inv_pos.mpr hx) (inv_pos.mpr hz)

end Dock
end PMix.Fixed
