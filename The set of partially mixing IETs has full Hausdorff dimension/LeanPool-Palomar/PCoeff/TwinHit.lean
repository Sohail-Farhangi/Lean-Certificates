module

public import PCoeff.TwinFamily
public import PCoeff.TwinBound
public import PCoeff.TwinEntrance
public import PCoeff.ChartMeasure

/-! # Every visit to the twin event gives a stationary hit -/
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


theorem Port.hit (D : Port r A J p) (C : Return.Cut r A J) (hs : Standard r)
    (hh : Pair p i j) (hi : o ≠ i) (hj : o ≠ j)
    (hd : 0 < d) (he : ∀ a ∈ slice J, ∀ b, b' ≤ a b)
    (hu : 0 < u) (h₁ : missRate p A d * u < b') (h₂ : u < b' * (Speed.length A)⁻¹ ^ 2)
    (hx : x ∈ slice J) (hz : z ∈ inlet r A)
    (ha : (x,z) ∈ D.event (twins p i j d u)) :
    (x,z) ∈ observed (test r A J) (Speed.length A * missRate p A d * u) := by
  obtain ⟨y,hy,rfl⟩ := D.exit C hx ha.1
  have hw := D.widths C ha.1
  obtain ⟨_,ht,hc⟩ := ha
  have hm := twins_estimate C hs D.left hx (inlet_source hz) hw hh hu.le hd (ht i) hc
  rw [mul_assoc]
  refine ⟨hz,D.block,y,hy,rfl,mem_test.mpr ⟨product ℝ D.start *ᵥ Order.atom i,?_,?_⟩⟩
  · exact tower_short C hs D.left D.right D.form hy hw (he y hy o) (hc o hi hj) h₂
  exact above_of_missed C hs hx (inlet_source hz)
    (mul_pos (rate_pos C p hd) hu).le (he _ hx) (hm.trans_lt h₁) hm

end Dock
end PMix.Fixed
