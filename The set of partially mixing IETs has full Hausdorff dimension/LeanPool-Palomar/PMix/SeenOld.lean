module

public import PMix.SeenRecord

/-! # Recovery of the two unscaled coordinates and their weak limit -/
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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


include A in
theorem record_old (j k : ℕ) : (recordLaw U ω j k).map Prod.snd =
    graph (exchange (evenOrder n) (U.family.parameter ω)) k := by
  apply ProbabilityMeasure.toMeasure_injective
  change (recordLaw U ω j k : Measure Picture).map Prod.snd = _
  rw [← (A.record_mp j k).map_eq,Measure.map_map measurable_snd (A.record_mp j k).measurable]
  let T := exchange (evenOrder n) (U.family.parameter ω)
  have ht : Measurable T := (exchange_preserves _ (U.family.normalized ω)).measurable
  change (μ.prod μ).map ((fun x ↦ (x,T^[k] x)) ∘ Prod.fst) = _
  rw [← Measure.map_map (graph_measurable ht k) measurable_fst,
    (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst).map_eq]
  rfl

variable {P : ProbabilityMeasure Picture} {ρ : CouplingSpace}

include A in
theorem picture_limit (hp : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 P)) :
    Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (P.map Prod.fst)) := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_fst
  simpa only [A.record_first] using hf

include A in
theorem old_limit (hp : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 P))
    (ht : Tendsto (fun j ↦ graph (exchange (evenOrder n) (U.family.parameter ω)) (k j))
      atTop (𝓝 ρ)) : P.map Prod.snd = ρ := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_snd
  simp only [A.record_old] at hf
  exact tendsto_nhds_unique hf ht

end Admitted
end PMix.Reversal.Atlas
