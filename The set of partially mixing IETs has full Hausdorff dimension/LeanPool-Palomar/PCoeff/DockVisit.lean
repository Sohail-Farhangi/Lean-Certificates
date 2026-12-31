module

public import PCoeff.DockDetect

/-! # Extracting the real lower bound from the two-label event -/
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


def coeff (r p : Rows (Fin k)) (A J : List (Arrow (Fin k))) (d : ℝ) :=
  (min (volume (middle p d)) 1).toReal * toll A d / (normalizer r A J).toReal

theorem coeff_pos (C : Return.Cut r A J) (hs : Standard r) (hd : 0 < d)
    (hv : 0 < volume (middle p d)) : 0 < coeff r p A J d := by
  have ht := ENNReal.toReal_pos_iff.mpr (norm_good C hs)
  exact div_pos (mul_pos (ENNReal.toReal_pos (lt_min hv zero_lt_one).ne'
    ((min_le_right _ (1 : ℝ≥0∞)).trans_lt ENNReal.one_lt_top).ne) (toll_pos C hd)) ht

theorem visit_ineq (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J))
    (hp : Reach r p) (hh : Pair p i j) (hu : u ∈ Ioo (0:ℝ) 1) (hd : 0 < d)
    (H : Detect r A J p d (twins p i j d u) G)
    (hG : MeasurableSet G) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    coeff r p A J d * u^(k-2) ≤ R*(pairedLaw r A J).real G + R⁻¹^n * moment r A J (n+1) := by
  have hn := ENNReal.toReal_pos_iff.mpr (norm_good C hs)
  have ht := toll_pos C hd
  have hu' := hu.1
  have hw := moment_nn C (n+1)
  have he := ((mul_le_mul_right (min_le_left (volume (middle p d)) 1)
      (ENNReal.ofReal (u^(k-2)))).trans (mean_lower C hs hc hp hh hu hd)).trans
        (mul_le_mul_right (detect_bound C hs hd H hG n hR) _)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (norm_good C hs).2.ne
    ENNReal.ofReal_ne_top) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (div_nonneg (add_nonneg (mul_nonneg hR.le measureReal_nonneg)
      (by positivity)) ht.le)] at h
  unfold coeff
  rw [mul_div_assoc',le_div_iff₀ ht] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  linarith only [h]

end Dock
end PMix.Fixed
