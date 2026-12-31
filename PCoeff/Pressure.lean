module

public import PCoeff.Affordable
public import PCoeff.Criteria
public import PCoeff.Infimum

/-! # The two word languages give one pressure -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι : Type*} {B A : Language ι} {bad : ∀ j, Set (Word ι (2*j+1))}
namespace Gauge
open Finset
variable (G : Gauge ι) {p : ℝ}


def highZ (A : Language ι) (p : ℝ) (n : ℕ) := G.K * G.Z A p n

theorem strip (h : Test B A bad) (hc : G.Affordable B bad) :
    Strip (G.Z B) (G.highZ A) (2*G.K) G.a G.b G.z where
  estimate _ hp := (G.boundary h hc hp).bracket G.K_ge (G.upper_mul h hp)
  lo n := G.mass_cont (B n)
  hi n := continuousOn_const.mul (G.mass_cont (A n))
  tilt _ hp _ hq hle n := G.mass_tilt (B n) hp hq hle
  pos := G.zpos

end Gauge
end Pressure
end PMix.Fixed
