module

public import PMix.OrbitAverage
public import PMix.OrbitDensity

/-! # Quantitative recurrence for pairs of events in an ergodic flow -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsProbabilityMeasure μ] {B : Set X}

variable {S : ℝ → X → X} {b : ℝ}


theorem ErgodicLaw.overlap (he : ErgodicLaw S μ)
    (hm : ∀ t, MeasurePreserving (S t) μ μ) (ha : MeasurableSet A)
    (hc : ∀ u v, S u ∘ S v = S (u+v)) (hz : S 0 = id)
    (h : ∀ t, μ.real (S t ⁻¹' A ∩ B) ≤ b) :
    μ.real B * μ.real A ≤ b := by
  have ht i := (hm i).measurable
  have hf n := (near_seq μ S A n).avg
  have hi := tendsto_integral_of_dominated_convergence (μ:=μ.restrict B)
    (F := sequence μ S A) (f := fun _ ↦ μ.real A) (fun _ ↦ (1:ℝ))
    (fun i ↦ ((hf i).meas ht ha).aestronglyMeasurable)
    (integrable_const _) (fun i ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg ((hf i).bounds x).1]
      exact ((hf i).bounds x).2) (ae_restrict_of_ae (he.density hm ha))
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hi
  refine le_of_tendsto hi (.of_forall fun i ↦ ?_)
  simpa only [hz,id_eq] using (hf i).overlap hm ha hc h 0

end PMix.Components
