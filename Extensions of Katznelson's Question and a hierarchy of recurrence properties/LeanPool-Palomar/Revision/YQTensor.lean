module
public import Revision.YQPair
public import Revision.YQRect
public import Revision.YQContinuous

/-! Testing first against one base multiplier and then against every finite fiber tuple separates the full product algebra. -/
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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [ν.IsOpenPosMeasure]
theorem tensor_total (x : B (μ.prod ν))
    (h : ∀ y (p : Packet K) (i : p.I),
      (B.state (μ.prod ν)).m (fst μ ν y * snd μ ν (lift ν (p.u i)) * x) = 0) :
    x = 0 := by
  apply rect_total
  intro y z
  have hz : down (measurePreserving_snd (μ:=μ) (ν:=ν)) (fst μ ν y * x) = 0 := by
    apply packet_total
    intro p i
    rw [pair,mul_right_comm]
    exact h y p i
  rw [mul_right_comm]
  unfold snd
  rw [← pair,hz,zero_mul,map_zero]

end Katznelson.Lifting.Fibres
end
