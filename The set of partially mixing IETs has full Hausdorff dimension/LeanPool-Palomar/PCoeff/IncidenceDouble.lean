module

public import PCoeff.IncidenceBand

/-! # Frostman mass in a transverse double band -/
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


def doubleCost (k : ℕ) (R M : ℝ) := 9 * (1+M)^2 * (2*(R+1+M+M))^k

theorem Density.two [IsFiniteMeasure μ] (h : Density μ D r)
    (hD : 0 ≤ D) (hr : r ∈ Ioc (0:ℝ) 1) (hs : r ≤ s) (ht : r ≤ t)
    (hR : 0 ≤ R) (hf : ‖f‖ ≤ M) (hg : ‖g‖ ≤ M)
    (hv : f v = 1) (hM : ‖v‖ ≤ M) (hw : g w = 1) (hz : f w = 0) (hN : ‖w‖ ≤ M) :
    μ.real (box R f s ∩ band g t) ≤ D * (doubleCost k R M * s * t) := by
  have ha := (norm_nonneg _).trans hM
  have hb := hr.1.trans_le hs
  have hc := hr.1.trans_le ht
  have hi (x : Space k) (hx : x ∈ box R f s ∩ band g t) :
      closedBall x r ⊆ box (R+1) f ((1+M)*s) ∩ band g ((1+M)*t) :=
    fun _ hy ↦ ⟨box_thick hf hs hr.2 hx.1 hy,band_thick hg ht hx.2 hy⟩
  refine (h.thicken hr.1 ((box_meas _ _ _).inter (meas_band _ _))
    ((box_meas _ _ _).inter (meas_band _ _))
    (measure_ne_top_of_subset Set.inter_subset_left (box_fin _ _ _)) hi).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  have hV := two_volume (r := (1+M)*s) (s := (1+M)*t) (R := R+1)
    (by positivity) (by positivity) one_pos hv hM hw hz (by rwa [one_mul]) (by positivity)
  rw [one_mul] at hV
  refine hV.trans_eq ?_
  unfold doubleCost
  ring

end Incidence

end PMix.Fixed
