module
public import Revision.YQPort

/-! Testing containment of a whole process by the transfer of an orthogonal complement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Acts (B μ)} {A : Base (B.state μ)} {Y Z : Process}

theorem Port.inside_iff (p : Port H Y) :
    p.Inside A ↔ ∀ w, A.e w = 0 → down p.mp w = 0 := by
  constructor
  · intro h w hw
    apply unique
    intro z
    rw [pair,(A.trivial_iff w).mp hw _ (h z),zero_mul,map_zero]
  intro h z
  let x := B.pull p.mp z
  let w := x - A.e x
  have hw : A.e w = 0 := by unfold w; rw [map_sub,A.idemp,sub_self]
  have he : w = 0 := by
    apply (B.state μ).separate
    change (B.state μ).m (w*(x-A.e x)) = 0
    rw [mul_sub,map_sub,(A.trivial_iff w).mp hw _ (A.mem x),sub_zero]
    rw [show x = B.pull p.mp z from rfl,← pair,h _ hw,zero_mul,map_zero]
  change x ∈ A.S
  exact (sub_eq_zero.mp he).symm ▸ A.mem x

end Katznelson.Lifting.Fibres
end
