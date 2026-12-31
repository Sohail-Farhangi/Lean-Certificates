module

public import PCoeff.HingeUnion

/-! # From product bands to a lower bound for stationary mass -/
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


def sharePrice (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (Y : Set (Fin k → ℝ)) : ℝ :=
  (min (volume Y) 1).toReal / (normalizer r A J).toReal

theorem sharePrice_pos (C : Return.Cut r A J) (hs : Standard r) {Y : Set (Fin k → ℝ)}
    (h : 0 < volume Y) : 0 < sharePrice r A J Y :=
  div_pos (ENNReal.toReal_pos (lt_min h zero_lt_one).ne'
    ((min_le_right _ (1 : ℝ≥0∞)).trans_lt ENNReal.one_lt_top).ne)
      (ENNReal.toReal_pos_iff.mpr (norm_good C hs))

theorem packet_price (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (hp : Reach r p) (L : Fan p i j w) (hd : 0 < d)
    (hu : u ∈ Ioo (0:ℝ) 1) (hσ : 0 < σ) (Hσ : Exponential r A J σ)
    (hT : 0 < T) (hR : 0 < R)
    (H : Picks r A J p i w R (packet p i j w d (Real.sqrt u) (budget k d * u)) G)
    (hG : MeasurableSet G) :
    sharePrice r A J (nursery p i j w d) * ((Hinge.count u:ℝ) * u^(k-1)) ≤
    ((T+R)*(pairedLaw r A J).real G + Real.exp (-(σ*T)) * expMass r A J σ) / R := by
  have hf := packet_event p i j w d (Real.sqrt u) (budget k d * u)
  have ha := L.pack_lower C.rank hd hu
  rw [kac C hs hc hp hf (read_gauge p w _)] at ha
  have he := ((mul_le_mul_right (min_le_left (volume (nursery p i j w d)) 1) _).trans ha).trans
    (mul_le_mul_right (picks_bound C hs L.toLoop H hG hσ Hσ hT hR) _)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (norm_good C hs).2.ne
    ENNReal.ofReal_ne_top) he
  have hm := mass_nn C σ
  have hp' := hu.1
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (div_nonneg (add_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (by positivity)) hR.le)] at h
  rw [sharePrice,div_mul_eq_mul_div,div_le_iff₀ (ENNReal.toReal_pos_iff.mpr (norm_good C hs))]
  rwa [mul_comm,mul_comm _ (normalizer r A J).toReal]

end Dock
end PMix.Fixed
