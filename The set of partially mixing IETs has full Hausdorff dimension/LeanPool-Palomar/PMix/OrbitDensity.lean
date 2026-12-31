module

public import PMix.ComponentErgodic

/-! # The orbit averages of every event under an ergodic law -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsProbabilityMeasure μ] {B : Set X}


omit [IsProbabilityMeasure μ] in
theorem ErgodicLaw.const_ae (he : ErgodicLaw T μ)
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace.CountablySeparated Y]
    {u : X → Y} (hm : Measurable u) (hi : ∀ i, u ∘ T i =ᵐ[μ] u) :
    ∃ c, ∀ᵐ x ∂μ, u x = c := by
  change ∃ c, u =ᵐ[μ] Function.const X c
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet (fun s hs ↦
    he _ (hs.preimage hm).nullMeasurableSet ?_)
  intro i
  filter_upwards [hi i] with x hx
  exact propext (show (u ∘ T i) x ∈ s ↔ u x ∈ s by rw [hx])

theorem ErgodicLaw.density (he : ErgodicLaw T μ)
    (hm : ∀ i, MeasurePreserving (T i) μ μ) (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ sequence μ T A n x) atTop (𝓝 (μ.real A)) := by
  have ht i := (hm i).measurable
  obtain ⟨c,hc⟩ := he.const_ae (measurable_signal μ ht ha) (signal_invariant hm ha)
  have h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ sequence μ T A n x) atTop (𝓝 c) := by
    filter_upwards [signal_ae ht ha,hc] with x hx h
    exact h ▸ hx
  have hc' := limit_mass hm ha h
  rw [probReal_univ,one_mul] at hc'
  rwa [hc']

end PMix.Components
