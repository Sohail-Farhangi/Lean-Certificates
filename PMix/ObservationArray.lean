module

public import PMix.ObservationReturns
public import PMix.ObservationTest

/-! # Countable arrays along a stationary orbit -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {T : Ω → Ω}

abbrev Values := ℚ → Finset ℕ → ℝ

/-- The only part of recurrence used for recovering invariance. -/
def Returns (d : ℕ → Values) : Prop :=
  ∀ q I, Tendsto (fun n ↦ d n q I) atTop (𝓝 0) → d 0 q I = 0

theorem returns_ae (h : MeasurePreserving T ρ ρ) {f : Ω → Values}
    (hf : ∀ q I, Measurable fun x ↦ f x q I) :
    ∀ᵐ x ∂ρ, Returns (fun n ↦ f (T^[n] x)) := by
  unfold Returns
  exact ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun I ↦ observation_returns h (hf q I)

end PMix.Observation
