module

public import PCoeff.DockPortMass

/-! # Mean count per split return in an arbitrary reachable chart -/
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


def region (p : Rows (Fin k)) (F : Set (Space k × Space k))
    (P : Space k × Space k → ℝ) :=
  admissible p ∩ Shell.strip (unit p F) P

theorem kac (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J)) (hp : Reach r p)
    (hf : Event F) (hg : Shell.Gauge (admissible p ∩ unit p F) P) :
    volume (region p F P) = normalizer r A J *
      ∑' d : Port r A J p, pairedLaw r A J (d.event F) := by
  have hm : MeasurableSet (Shell.strip (unit p F) P) :=
    (event_unit p hf).meas.inter (measurableSet_Ioc.preimage hg.meas)
  rw [region,partition C hs hc hp hm,← ENNReal.tsum_mul_left]
  exact tsum_congr fun d ↦ d.mass C hs hf hg

end Dock
end PMix.Fixed
