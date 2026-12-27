module
public import Revision.YQDual
public import Revision.YQRule
public import Revision.YQFactor

/-! Capture over a compact successor. The lifted skew product need not itself be a factor of the coordinate process. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
open HaarFrames Reduction
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Acts (B μ)} {A : Base (B.state μ)} {Y Z : Process}
theorem Port.successor (h : Saturated A H) (p : Port H Y) (q : Levels.Factor Y Z)
    (s : BasedStep (Y:=Y) (Z:=Z) q.π) (ih : (p.below q).Inside A) : p.Inside A := by
  obtain ⟨K,_,_,_,_,_,_,ν,_,_,_,a,c,hc⟩ := s
  have low (z) : B.pull p.mp (B.pull q.mp z) ∈ A.S := by
    rw [B.pull_comp]
    exact ih z
  have seen (v : Packet K) (i : v.I) : B.pull p.mp (branch c v i) ∈ A.S :=
    h.observes p (branch c v) (fun n i j => B.pull q.mp (entry a v n i j))
      (fun _ _ _ => low _) (step_forward c q hc v) (step_backward c q hc v) i
  rw [p.inside_iff]
  intro w hw
  apply pull_inj c.mp
  rw [map_zero]
  apply tensor_total
  intro z v i
  change (B.state (Z.μ.prod ν)).m
    (fst Z.μ ν z * coord v ν Z i * B.pull c.mp (down p.mp w)) = 0
  rw [← pair,lower c q hc,mul_comm,pair,map_mul (B.pull p.mp)]
  exact (A.trivial_iff w).mp hw _ (A.S.mul_mem (low z) (seen v i))

end Katznelson.Lifting.Fibres
end
