module
public import Revision.YPTotal
public import Revision.ZMBases

/-! Continuous functions as bounded algebra elements, and uniqueness by testing all packet coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
open HaarFrames
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
def lift (ν : Measure K) (f : C(K,ℝ)) : B ν :=
  B.make ν f f.continuous.measurable ⟨‖f‖,fun k => f.norm_coe_le_norm k⟩

omit [Group K] [IsTopologicalGroup K] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem lift_ae (f : C(K,ℝ)) : (lift ν f).rep =ᵐ[ν] f := B.make_rep

variable [ν.IsOpenPosMeasure]
theorem packet_total (x : B ν)
    (h : ∀ p : Packet K, ∀ i : p.I, (B.state ν).m (x * lift ν (p.u i)) = 0) :
    x = 0 := by
  apply B.injective
  rw [B.vec_zero]
  apply HaarFrames.total
  intro p i
  have he : embed ν (p.u i) = (lift ν (p.u i)).vec :=
    Lp.ext ((ContinuousMap.coeFn_toLp ν _).trans
      ((B.ae _).trans (lift_ae _)).symm)
  rw [he,B.inner,mul_comm,h]

end Katznelson.Lifting.Fibres
end
