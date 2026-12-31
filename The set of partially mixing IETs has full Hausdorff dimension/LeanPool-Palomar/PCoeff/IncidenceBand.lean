module

public import PCoeff.IncidenceDensity

/-! # Bounds for the mass in a band -/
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


theorem band_thick (hM : ‖f‖ ≤ M) (hr : r ≤ s) (hx : x ∈ band f s)
    (hy : y ∈ closedBall x r) : y ∈ band f ((1+M)*s) := by
  have he : |f (y-x)| ≤ M * s := by
    rw [← Real.norm_eq_abs]
    rw [mem_closedBall,dist_eq_norm] at hy
    exact (f.le_opNorm _).trans (mul_le_mul hM (hy.trans hr)
      (norm_nonneg _) ((norm_nonneg _).trans hM))
  change |f y| ≤ _
  rw [add_mul,one_mul,← sub_add_cancel y x,map_add,add_comm]
  exact (abs_add_le ..).trans (add_le_add hx he)

theorem box_thick (hM : ‖f‖ ≤ M) (hr : r ≤ s) (hr' : r ≤ 1)
    (hx : x ∈ box R f s) : closedBall x r ⊆ box (R+1) f ((1+M)*s) := by
  intro y hy
  refine ⟨?_,band_thick hM hr hx.2 hy⟩
  rw [mem_closedBall,add_comm R]
  exact (dist_triangle y x 0).trans (add_le_add ((mem_closedBall.mp hy).trans hr') hx.1)

def bandCost (k : ℕ) (R M : ℝ) := 3 * (1+M) * (2*(R+1+M))^k

theorem Density.one [IsFiniteMeasure μ] (h : Density μ D r)
    (hD : 0 ≤ D) (hr : r ∈ Ioc (0:ℝ) 1) (hs : r ≤ s)
    (hR : 0 ≤ R) (hf : ‖f‖ ≤ M) (hv : f v = 1) (hM : ‖v‖ ≤ M) :
    μ.real (box R f s) ≤ D * (bandCost k R M * s) := by
  have ha := (norm_nonneg _).trans hM
  have hb := hr.1.trans_le hs
  refine (h.thicken hr.1 (box_meas _ _ _) (box_meas _ _ _) (box_fin _ _ _)
    (fun _ hx ↦ box_thick hf hs hr.2 hx)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD
  refine (one_volume (by positivity) hv hM (by positivity)).trans_eq ?_
  unfold bandCost
  ring

end Incidence

end PMix.Fixed
