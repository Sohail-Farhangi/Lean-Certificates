module

public import PMix.ComponentTestMass
public import PMix.ComponentExtreme

/-! # A countable certificate for ergodicity of a component -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [MeasurableSpace.CountablyGenerated X] {ν : Measure X} [IsProbabilityMeasure ν]

def ConstantSignals (μ : Measure X) (T : I → X → X) (ν : Measure X) : Prop :=
  ∀ J : Finset ℕ, ∃ c, ∀ᵐ x ∂ν,
    Tendsto (fun n ↦ sequence μ T (test X J) n x) atTop (𝓝 c)

theorem ergodic_of_signals (hm : ∀ i, MeasurePreserving (T i) ν ν)
    (h : ConstantSignals μ T ν) : ErgodicLaw T ν := by
  apply extreme hm
  intro s _ ht
  have : IsFiniteMeasure (ν s • ν) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact measure_lt_top _ _⟩
  apply test_ext
  intro J
  obtain ⟨c,hc⟩ := h J
  have h₁ := limit_mass hm (test_meas J) hc
  have h₂ := limit_mass ht (test_meas J) (ae_restrict_of_ae hc)
  rw [probReal_univ,one_mul] at h₁
  rw [h₂,measureReal_restrict_apply_univ,← h₁]
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]

end PMix.Components
