module

public import PMix.VariationStable

/-! # Simultaneous translation with a fixed displacement coordinate -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal


abbrev Plane := ℝ × ℝ
abbrev Graph := Plane × Plane

def slide (t : ℝ) : C(Graph,Graph) :=
  ⟨fun p ↦ (p.1,p.2 + (t,0)),continuous_fst.prodMk (continuous_snd.add continuous_const)⟩

theorem slide_cont : Continuous slide := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Graph ↦ (p.2.1,p.2.2 + (p.1,0)))
  fun_prop

variable {m : Measure Plane} [IsFiniteMeasure m]

theorem slide_preserve (t : ℝ) :
    MeasurePreserving (slide t) (m.prod volume) (m.prod volume) := by
  have : (volume : Measure Plane).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)).IsAddRightInvariant
  exact (MeasurePreserving.id m).prod
    (measurePreserving_add_right (volume : Measure Plane) (t,0))

theorem slide_stable {ν : Measure Graph} [IsFiniteMeasure ν]
    (h : ν ≪ m.prod volume) : Stable ν (fun t ↦ slide t) := by
  refine stable_of_ac h slide_cont.continuousAt slide_preserve ?_
  ext p <;> simp [slide]

end PMix.Variation
