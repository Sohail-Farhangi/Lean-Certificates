module

public import PCoeff.IncidenceChange

/-! # Quantitative gain from cancellation at separated directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}


def gain (k : ℕ) (R M : ℝ) := 36*M*(2*(R+M+M+M))^k

theorem change_bound (hr : 0 < r) (hd : r ≤ d) (ht : |t| ≤ r) (hR : 0 ≤ R)
    (hv : f v = 1) (hM : ‖v‖ ≤ M) (hw : g w = 1)
    (hz : f w = 0) (hN : d * ‖w‖ ≤ M) :
    d^2 * |changeAt R r f g t| ≤ gain k R M * r := by
  have hp := hr.trans_le hd
  have ha := (norm_nonneg v).trans hM
  have hb : ‖t • w‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (ht.trans hd) (norm_nonneg _)).trans hN
  have hu := bound_integral ((box_meas _ _ _).inter (meas_band _ _))
    (measure_ne_top_of_subset Set.inter_subset_left (box_fin _ _ _))
    (fun x ↦ change_support (R := R) hr hb f g (x := x))
    (fun x ↦ change_point hr ht f g w x R)
  rw [← shift_change hz hw] at hu
  have hi := two_volume hr hr hp hv hM hw hz hN (add_nonneg hR ha)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg d)).trans ?_
  calc
    _ = r * (2/r * (2/r)) * ((d * ‖w‖) *
        (d * volume.real (box (R+M) f r ∩ band g r))) := by ring
    _ ≤ r * (2/r * (2/r)) * (M * (3*r * (3*r * (2*(R+M+M+M))^k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hN hi
        (mul_nonneg hp.le measureReal_nonneg) ha) (by positivity)
    _ = _ := by unfold gain; field_simp; ring

theorem correlation_gain (hr : 0 < r) (hd : r ≤ d) (hR : 0 ≤ R)
    (hv : f v = 1) (hM : ‖v‖ ≤ M) (hw : g w = 1)
    (hz : f w = 0) (hN : d * ‖w‖ ≤ M) :
    d^2 * |correlation R r f g| ≤ gain k R M * r := by
  have hs : |r/2| ≤ r := by rw [abs_of_pos (half_pos hr)]; exact half_le_self hr.le
  have h₁ := change_bound hr hd hs hR hv hM hw hz hN
  have h₂ := change_bound hr hd (show |-(r/2)| ≤ r by rwa [abs_neg]) hR hv hM hw hz hN
  have hi := mul_le_mul_of_nonneg_left
    (abs_add_le (changeAt R r f g (r/2)) (changeAt R r f g (-(r/2)))) (sq_nonneg d)
  rw [← correlation_mix hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hi
  linarith only [h₁,h₂,hi,mul_nonneg (sq_nonneg d) (abs_nonneg (correlation R r f g))]

end Incidence

end PMix.Fixed
