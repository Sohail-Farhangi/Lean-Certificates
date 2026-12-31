module

public import PCoeff.IncidencePacked

/-! # Volume costs for one and two independent bands -/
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


def box (R : ℝ) (f : Space k →L[ℝ] ℝ) (r : ℝ) :=
  closedBall (0 : Space k) R ∩ band f r

theorem box_meas (R : ℝ) (f : Space k →L[ℝ] ℝ) (r : ℝ) : MeasurableSet (box R f r) :=
  measurableSet_closedBall.inter (meas_band _ _)

theorem box_fin (R : ℝ) (f : Space k →L[ℝ] ℝ) (r : ℝ) : volume (box R f r) ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_left (ball_fin _ _)

theorem one_volume (hr : 0 < r) (hv : f v = 1) (hM : ‖v‖ ≤ M)
    (hR : 0 ≤ R) :
    volume.real (box R f r) ≤ 3*r * (2*(R+M))^k := by
  have ha : 0 ≤ M := (norm_nonneg _).trans hM
  have hb := packed (E := box R f r) hr one_pos Set.inter_subset_right hv
    (box_meas _ _ _) (ball_fin 0 (R+M)) (fun _ _ ht hx ↦
      subtract_shift ht (by rw [one_mul]; exact hM) hx.1)
  rwa [one_mul,Upper.point_volume _ (add_nonneg hR ha)] at hb

theorem two_volume (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (hv : f v = 1) (hM : ‖v‖ ≤ M) (hw : g w = 1)
    (hz : f w = 0) (hN : d * ‖w‖ ≤ M) (hR : 0 ≤ R) :
    d * volume.real (box R f r ∩ band g s) ≤ 3*s * (3*r * (2*(R+M+M))^k) := by
  have h (x : Space k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) d)
      (hx : x + t • w ∈ box R f r ∩ band g s) : x ∈ box (R+M) f r := by
    refine ⟨subtract_shift ht hN hx.1.1,?_⟩
    have he : |f (x+t • w)| ≤ r := hx.1.2
    rwa [map_add,map_smul,hz,smul_zero,add_zero] at he
  have ha := packed hs hd Set.inter_subset_right hw ((box_meas _ _ _).inter (meas_band _ _))
    (box_fin _ _ _) h
  exact ha.trans (mul_le_mul_of_nonneg_left
    (one_volume hr hv hM (add_nonneg hR ((norm_nonneg v).trans hM))) (by positivity))

end Incidence

end PMix.Fixed
