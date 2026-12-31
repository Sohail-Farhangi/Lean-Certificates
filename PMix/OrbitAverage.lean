module

public import PMix.ComponentErgodic

/-! # An overlap bound passes to all binary orbit averages -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsProbabilityMeasure μ] {B : Set X}

variable {S : ℝ → X → X} {b : ℝ}


theorem Average.overlap (hf : Average S A f) (hm : ∀ t, MeasurePreserving (S t) μ μ)
    (ha : MeasurableSet A) (hc : ∀ u v, S u ∘ S v = S (u+v))
    (h : ∀ t, μ.real (S t ⁻¹' A ∩ B) ≤ b) :
    ∀ t, (∫ x in B, f (S t x) ∂μ) ≤ b := by
  induction hf with
  | seed =>
    intro t
    have he : (fun x ↦ A.indicator (fun _ ↦ (1:ℝ)) (S t x)) =
        (S t ⁻¹' A).indicator (fun _ ↦ (1:ℝ)) := by
      ext x
      by_cases h : S t x ∈ A <;> simp [h]
    have ht := ha.preimage (hm t).measurable
    rw [he,integral_indicator ht,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply ht]
    exact h t
  | pull h i ih =>
    intro t
    have he (x : X) : S i (S t x) = S (i+t) x := congrFun (hc i t) x
    simp only [Function.comp_apply,he]
    exact ih _
  | @half f g h₁ h₂ ih₁ ih₂ =>
    intro t
    have ht i := (hm i).measurable
    have hu : Integrable (fun x ↦ f (S t x)) (μ.restrict B) :=
      ((h₁.pull t).integrable (μ:=μ) ht ha).integrableOn
    have hv : Integrable (fun x ↦ g (S t x)) (μ.restrict B) :=
      ((h₂.pull t).integrable (μ:=μ) ht ha).integrableOn
    rw [integral_div,integral_add hu hv]
    linarith only [ih₁ t,ih₂ t]

end PMix.Components
