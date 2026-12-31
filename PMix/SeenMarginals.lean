module

public import PMix.SeenPair

/-! # Both coordinates have exactly the stage area law -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



include A in
theorem seen_marginals (j k : ℕ) :
    (seen U ω j k).map Prod.fst = panel U ω j ∧
    (seen U ω j k).map Prod.snd = panel U ω j := by
  have ho := A.obs_mp j k
  have ht := toss_mp (U.family.normalized ω) k
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    change ((seen U ω j k : Measure Graph).map Prod.fst) = _
    rw [← ho.map_eq,Measure.map_map measurable_fst ho.measurable]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change ((seen U ω j k : Measure Graph).map Prod.snd) = _
  rw [← ho.map_eq,Measure.map_map measurable_snd ho.measurable,A.panel_eq]
  exact ((A.scan_mp j).comp ht).map_eq

end Admitted
end PMix.Reversal.Atlas
