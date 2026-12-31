module

public import PCoeff.GridBox

/-! # Counting selected centers by ambient volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


variable {E : Finset (Space d)}

theorem union_volume (hH : 1 ≤ H) (hb : 0 < b) (hs : across s H)
    (he : (E : Set _) ⊆ s) (hp : apart b E) :
    volume.real (⋃ z, points H b E z) = (E.card:ℝ) * levels b * (2*b)^d := by
  rw [measureReal_iUnion_fintype (separate hH hb hs he hp)
    (fun _ ↦ measurableSet_closedBall) (fun _ ↦ by
      rw [points,Real.volume_pi_closedBall _ hb.le]; exact ENNReal.ofReal_ne_top)]
  simp only [points,point_volume _ hb.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]

theorem Box.compare (Q : Box s H C r) (hH : 1 ≤ H) (hC : 0 < C)
    (he : (E : Set _) ⊆ s) (hp : apart (scale r) E) :
    (E.card:ℝ) * levels (scale r) * (2*scale r)^d ≤
    (2*(size H C * exp (-r)))^d := by
  have hh := mul_nonneg (size_nn hH hC) (exp_pos (-r)).le
  have hm := Q.vol.measure_preimage
    (show MeasurableSet (closedBall (0:Space d) (size H C * exp (-r))) from measurableSet_closedBall).nullMeasurableSet
  rw [← union_volume hH (scale_pos r) Q.normal he hp, ← point_volume (0:Space d) hh]
  refine (measureReal_mono (Q.inside hH hC he) ?_).trans_eq ?_
  · rw [hm,Real.volume_pi_closedBall _ hh]
    exact ENNReal.ofReal_ne_top
  rw [measureReal_def,hm]
  rfl

end Upper

end Radial

end PMix.Fixed
