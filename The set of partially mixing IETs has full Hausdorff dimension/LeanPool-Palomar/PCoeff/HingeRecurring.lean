module

public import PCoeff.HingeKac
public import PCoeff.HingeLog
public import PCoeff.ChartMeasure

/-! # The Kac lower bound specialized to the main observable -/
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

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}

open Prism
variable {B σ T : ℝ}


theorem recurring (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (hp : Reach r p) (L : Fan p i j w) (hs' : Simple p) (hd : 0 < d)
    (hr : Mosaic.Rail r o) (he : ∀ x ∈ slice J, Order.Distinct r o x b')
    (hb : 0 < b') (hσ : 0 < σ) (Hσ : Exponential r A J σ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), sharePrice r A J (nursery p i j w d) *
      ((Hinge.count u:ℝ) * u^(k-1)) ≤
      ((Hinge.cut k σ u + Hinge.offset u) * bulk (test r A J) (budget k d * u) +
        u^k * expMass r A J σ) / Hinge.offset u := by
  have hl := fee_pos C
  have h : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [unit_small,h.eventually (gt_mem_nhds hb),
    h.eventually (gt_mem_nhds (mul_pos hb (pow_pos hl 2))),
    cost_small.eventually (gt_mem_nhds (mul_pos hd hl)),
    offset_top.eventually (eventually_gt_atTop 0),
    (dilate (budget_pos k hd)).eventually unit_small] with u hu h₁ h₂ h₃ h₄ h₅
  have ht : 0 < Hinge.cut k σ u := by
    have hk : 0 < (k:ℝ) := zero_lt_one.trans C.large
    unfold Hinge.cut
    positivity
  rw [← cut_rate hσ hu.1 k]
  exact packet_price C hs hc hp L hd hu hσ Hσ ht h₄
    (picks_packet C hs L.toLoop hs' L.apart.2 hd (fun x hx ↦ (he x hx).1)
      (Real.sqrt_pos_of_pos hu.1) (le_of_lt h₁) h₂ (le_of_lt h₃) _)
    (observed_meas C hs hr he hb h₅.2)

end Dock
end PMix.Fixed
