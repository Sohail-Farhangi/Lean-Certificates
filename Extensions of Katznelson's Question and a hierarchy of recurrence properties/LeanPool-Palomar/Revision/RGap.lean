module
public import Revision.RDistance

/-! Measurability and covariance of the profile detecting forbidden transitions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

def signal (hd : MeasurableSet D) : Profile p where
  F := p.gap D u
  cont := p.regular D u
  meas x := by
    apply Measurable.iInf
    intro i
    exact Measurable.ite ((Z.mp i).measurable hd)
      (((p.meas i).mul measurable_const).dist measurable_const) measurable_const
  eq j z x := by
    unfold gap
    rw [← (Equiv.addRight j).iInf_comp (g := p.atTime D u z ((p.c j z)⁻¹*x))]
    apply iInf_congr
    intro i
    simp only [atTime,Equiv.coe_addRight,Z.add,p.add,mul_assoc,mul_inv_cancel_left]

omit [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K] in
theorem hits {z : Z.Y} {i : ℤ} (hz : Z.R i z ∈ D) :
    p.gap D u z ((p.c i z)⁻¹*u) ≤ 0 := by
  apply ciInf_le_of_le (p.lower D u z _) i
  simp [atTime,hz]

omit [CompactSpace K] [BorelSpace K] [IsTopologicalGroup K] in
theorem misses {z : Z.Y} {ε : ℝ} (he : 0 < ε)
    (hz : ∀ i, Z.R i z ∈ D → p.c i z ∉ Metric.ball u ε) : 0 < p.gap D u z 1 := by
  refine (lt_min he zero_lt_one).trans_le (le_ciInf fun i => ?_)
  unfold atTime
  split
  next h =>
    rw [mul_one]
    exact (min_le_left ε 1).trans (not_lt.mp (hz i h))
  next => exact min_le_right _ _

end Raw
end Reduction

end Katznelson.Lifting
end
