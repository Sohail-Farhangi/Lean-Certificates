module

public import PMix.SlideProbability
public import PMix.SlidePair

/-! # The two marginals on a path are the same planar area -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)

theorem marginal {ν : Measure (P.rows A 0).Pair} [IsProbabilityMeasure ν]
    (hv : ∀ t, MeasurePreserving ((P.rows A 0).V.together.move t) ν ν)
    {f : (P.rows A 0).Pair → (P.rows A 0).Points} (hf : Measurable f)
    (he : ∀ t, f ∘ (P.rows A 0).V.together.move t = (P.rows A 0).V.move t ∘ f) :
    ν.map f = (P.rows A 0).area := by
  have : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,
    preimage_univ,measure_univ]⟩
  apply P.eq_area A
  intro t
  refine ⟨(P.rows A 0).vertical_meas t,?_⟩
  rw [Measure.map_map ((P.rows A 0).vertical_meas t) hf,← he t,
    ← Measure.map_map hf (hv _).measurable,(hv _).map_eq]

theorem marginals {ν : Measure (P.rows A 0).Pair} [IsProbabilityMeasure ν]
    (hv : ∀ t, MeasurePreserving ((P.rows A 0).V.together.move t) ν ν) :
    ν.map Prod.fst = (P.rows A 0).area ∧ ν.map Prod.snd = (P.rows A 0).area :=
  ⟨P.marginal A hv measurable_fst (fun _ ↦ rfl),P.marginal A hv measurable_snd (fun _ ↦ rfl)⟩

end Path
end PMix.Reversal.Atlas
