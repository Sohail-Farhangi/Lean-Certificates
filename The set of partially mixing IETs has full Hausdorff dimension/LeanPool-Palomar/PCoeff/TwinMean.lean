module

public import PCoeff.TwinRegion

/-! # A volume lower bound with one more free label than in a single lap -/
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

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


theorem mean_lower (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (hp : Reach r p) (hh : Pair p i j)
    (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < d) :
    ENNReal.ofReal (u^(k-2)) * volume (middle p d) ≤ normalizer r A J *
      ∑' D : Port r A J p, pairedLaw r A J (D.event (twins p i j d u)) := by
  rw [← kac C hs hc hp (twins_event ..) (read_gauge p i _),← box_volume hh.1 hu.1,
    ← Measure.prod_prod,← Measure.volume_eq_prod]
  exact measure_mono (box_inside p hu hd)

end Dock
end PMix.Fixed
