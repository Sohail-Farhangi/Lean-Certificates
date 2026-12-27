module
public import Revision.JIso
public import Revision.JBelow
public import Revision.JApprox

/-! A factor is reachable if each of its ergodic laws has a measurable compact tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

open MeasureTheory Lifting

def Shown : Prop :=
  ∀ [_m : MeasurableSpace A.Out] [BorelSpace A.Out] (μ : ProbabilityMeasure A.Out)
    (he : A.run.ErgodicLaw μ), SkewTower (measured he.1)

theorem next (h : T.Minimal) (hs : A.Shown) (g : A.Gauge) : g.fine.Shown := by
  intro m _ μ he
  let _ := g.fine.met h
  let _ := A.met h
  let _ := metrizableSpaceMetric g.fine.Out
  let : Fact (Drive.Distal g.fine.run) := ⟨g.fine.distal h⟩
  let : MeasurableSpace A.Out := borel _
  let : BorelSpace A.Out := ⟨rfl⟩
  obtain ⟨hp,ho,hc,d,hd⟩ := g.isoOver h
  obtain ⟨x,_⟩ := (ae_of_all (μ : Measure g.fine.Out) (fun _ => trivial)).exists
  let a : Frames.Data g.fine.run A.run := ⟨g.between,hp,ho,hc,d,hd,x⟩
  have hh := a.factor.ergodic he
  exact .step (hs _ hh) (pair_ergodic hh) (a.step (g.fine.factor.minimal h) he)

end Kin

end Katznelson.Hull
end
