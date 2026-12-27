module
public import Revision.YQLower
public import Revision.YQTransform

/-! Projecting the finite matrix identities through a compact cover over the same base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
open HaarFrames Reduction
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {Z Y : Process} {a : Raw Z K} (c : RawCover a ν Y) (q : Levels.Factor Y Z)
    (hc : ∀ᵐ z ∂Z.μ.prod ν, q.π (c.π z) = z.1)
def branch (p : Packet K) (i : p.I) := down c.mp (coord p ν Z i)
include hc in
theorem step_forward (p : Packet K) (n : ℤ) (i : p.I) :
    B.pull (Y.mp n) (branch c p i) =
      ∑ j, B.pull q.mp (entry a p n i j) * branch c p j := by
  unfold branch
  rw [← eq_down,forward,map_sum]
  exact sum_congr rfl fun j _ => lower c q hc _ _

include hc in
theorem step_backward (p : Packet K) (n : ℤ) (i : p.I) :
    branch c p i =
      ∑ j, B.pull q.mp (entry a p n j i) * B.pull (Y.mp n) (branch c p j) := by
  unfold branch
  rw [backward a p n i,map_sum]
  exact sum_congr rfl fun j _ => by rw [lower c q hc,eq_down]

end Katznelson.Lifting.Fibres
end
