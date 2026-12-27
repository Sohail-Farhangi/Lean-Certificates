module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Continuity of the real-valued probability of increasing and decreasing windows. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]


theorem limit_union {U : ℕ → Set X} (h : Monotone U) :
    Tendsto (fun n => μ.real (U n)) atTop (𝓝 (μ.real (⋃ n, U n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)

theorem limit_inter {U : ℕ → Set X} (h : Antitone U) (hm : ∀ n, MeasurableSet (U n)) :
    Tendsto (fun n => μ.real (U n)) atTop (𝓝 (μ.real (⋂ n, U n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun i => (hm i).nullMeasurableSet (μ:=μ)) h ⟨0,measure_ne_top _ _⟩)

end Katznelson.TailBound
end
