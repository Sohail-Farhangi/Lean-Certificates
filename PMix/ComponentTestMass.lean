module

public import PMix.ComponentMass
public import PMix.ComponentSignal

/-! # Any invariant law with a constant signal has the indicated test mass -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable {ν : Measure X} [IsFiniteMeasure ν]

theorem limit_mass (hm : ∀ i, MeasurePreserving (T i) ν ν) (ha : MeasurableSet A)
    {c : ℝ} (h : ∀ᵐ x ∂ν, Tendsto (fun n ↦ sequence μ T A n x) atTop (𝓝 c)) :
    ν.real A = ν.real univ * c := by
  have ht i := (hm i).measurable
  have hf n := (near_seq μ T A n).avg
  have he := tendsto_integral_of_dominated_convergence (F := sequence μ T A)
    (f := fun _ ↦ c) (fun _ ↦ (1:ℝ)) (fun i ↦ ((hf i).meas ht ha).aestronglyMeasurable)
    (integrable_const _) (fun i ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg ((hf i).bounds x).1]
      exact ((hf i).bounds x).2) h
  rw [integral_const,smul_eq_mul] at he
  exact tendsto_nhds_unique
    (show Tendsto (fun i ↦ ∫ x, sequence μ T A i x ∂ν) atTop (𝓝 (ν.real A)) by
      simp only [fun i ↦ (hf i).integral hm ha]
      exact tendsto_const_nhds) he

end PMix.Components
