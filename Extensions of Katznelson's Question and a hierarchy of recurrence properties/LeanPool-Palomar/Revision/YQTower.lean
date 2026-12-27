module
public import Revision.YQPoint
public import Revision.YQSmall
public import Revision.YQSuccessor

/-! The full tower is captured, including limits in the measure-algebra sense. -/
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
theorem Port.limit {I : Type} {X : I → Process} (p : Port H Y)
    (a : Levels.Approx Y (fun Z => ∃ i, X i = Z))
    (ih : ∀ i, ∀ r : Port H (X i), r.Inside A) : p.Inside A := by
  rw [p.inside_iff]
  intro w hw
  apply all_events
  intro s hs
  apply approximate _ _ hs
  intro δ hd
  obtain ⟨_,⟨i,rfl⟩,q,t,ht,h₁,h₂⟩ := a s hs δ hd
  refine ⟨q.π ⁻¹' t,q.mp.measurable ht,h₂,h₁,?_⟩
  rw [← event_int _ (q.mp.measurable ht),← pull_event q.mp ht,mul_comm,pair,B.pull_comp]
  exact (A.trivial_iff w).mp hw _ (ih i (p.below q) (event _ ht))

theorem Port.tower (h : Saturated A H) (hy : BasedTower Y) (p : Port H Y) : p.Inside A := by
  induction hy with
  | point hz => exact p.point hz
  | step _ q s ih => exact p.successor h q s (ih _)
  | limit X _ b ih => exact p.limit b ih

end Katznelson.Lifting.Fibres
end
