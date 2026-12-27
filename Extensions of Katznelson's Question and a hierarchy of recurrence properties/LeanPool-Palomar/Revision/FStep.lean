module
public import Revision.FSystem
public import Revision.FKeys
public import Revision.WFactor

/-! Each isometric step in a minimal distal tower yields a compact Haar cover of its ergodic law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

namespace Data
variable (a : Data T S) [T2Space Y] [CompactSpace X] [Fact (Distal T)]

def right : Generic.Right a.run a.Keys where
  act := a.act
  cont := a.act_cont
  one _ := rfl
  mul _ _ _ := rfl
  commute _ _ _ := rfl

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem step (h : T.Minimal) {μ : ProbabilityMeasure X} (he : T.ErgodicLaw μ) :
    SkewStep (measured (a.factor.ergodic he).1) (measured he.1) := by
  let : MetrizableSpace a.Space := a.met
  let : MetrizableSpace a.Keys := a.met_keys
  let _ := metrizableSpaceMetric a.Keys
  let : MeasurableSpace a.Space := borel a.Space
  let : BorelSpace a.Space := ⟨rfl⟩
  let e := a.evalFactor h
  obtain ⟨ρ,hρ,hp⟩ := e.lift_ergodic he
  have hm : MeasurePreserving e.f (ρ:Measure a.Space) (μ:Measure X) :=
    ⟨e.cont.measurable,congrArg ProbabilityMeasure.toMeasure hp⟩
  have hb : MeasurePreserving a.base (ρ:Measure a.Space) (μ.map a.factor.f : Measure Y) :=
    (show MeasurePreserving a.factor.f (μ:Measure X) (μ.map a.factor.f : Measure Y) from
      ⟨a.hp.measurable,rfl⟩).comp hm
  have hc := a.right.step hρ (measured (a.factor.ergodic he).1) a.base a.base_cont hb
    a.base_run a.transport a.free
  exact hc.factor (Y:=measured he.1) e.f hm e.intertwine

end Data

end Katznelson.Lifting.Frames
end
