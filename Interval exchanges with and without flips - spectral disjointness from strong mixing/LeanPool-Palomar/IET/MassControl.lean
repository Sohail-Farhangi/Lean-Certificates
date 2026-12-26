module

public import IET.MassUnique
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A positive control measure for the full complex weak limit

The singular component must be retained to interpret the frequency
support of the weak limit. A complex limit is represented as an
integrable function against a finite positive measure. The density
relative to a reference measure is recovered by ordinary Lebesgue
decomposition of the positive measure.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] {μ ρ σ : Measure X}
  {l : Filter ℕ} {g h : ℕ → X → ℂ} {j k : X → ℂ}

/-- The absolutely continuous component of j dρ relative to μ. -/
def acPart (ρ μ : Measure X) (j : X → ℂ) (x : X) : ℂ := (ρ.rnDeriv μ x).toReal • j x

theorem acPart_integrable [IsFiniteMeasure ρ] (hj : Integrable j ρ) :
    Integrable (acPart ρ μ j) μ :=
  (integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv ρ μ)
    (ρ.rnDeriv_lt_top μ)).mp (hj.mono_measure (ρ.withDensity_rnDeriv_le μ))

theorem acPart_integral [IsFiniteMeasure ρ] (f j : X → ℂ) :
    (∫ x, f x * acPart ρ μ j x ∂μ) =
      ∫ x, f x * j x ∂μ.withDensity (ρ.rnDeriv μ) := by
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)]
  simp only [acPart, mul_smul_comm]

variable [TopologicalSpace X] [BorelSpace X]

/-- Representation of the entire weak limit by j dρ. -/
structure Control (μ : Measure X) (l : Filter ℕ) (g : ℕ → X → ℂ)
    (ρ : Measure X) (j : X → ℂ) : Prop where
  term : ∀ n, Integrable (g n) μ
  density : Integrable j ρ
  tendsto : ∀ φ : X →ᵇ ℂ, Tendsto (fun n => ∫ x, φ x * g n x ∂μ) l (𝓝 (∫ x, φ x * j x ∂ρ))

theorem Control.ac [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (hc : Control μ l g ρ j) :
    AC μ l g (acPart ρ μ j) := by
  let η := ρ.singularPart μ
  have hj : Integrable j η := hc.density.mono_measure (Measure.singularPart_le _ _)
  have hp : 0 ≤ᵐ[η] (fun x => ‖j x‖) := .of_forall fun _ => norm_nonneg _
  let W := ofDensity hj.norm hp
  have hs : (W : Measure X) ⟂ₘ μ :=
    (ρ.mutuallySingular_singularPart μ).mono_ac (withDensity_absolutelyContinuous _ _) .rfl
  refine ⟨hc.term, acPart_integrable hc.density, W, inferInstance, hs, fun φ => ?_⟩
  refine ⟨_, hc.tendsto φ, ?_⟩
  have he : (∫ x, φ x * j x ∂ρ) =
      (∫ x, φ x * j x ∂η) + ∫ x, φ x * acPart ρ μ j x ∂μ := by
    rw [acPart_integral]
    conv_lhs => rw [← Measure.singularPart_add_rnDeriv ρ μ]
    exact integral_add_measure (integrable_mul_test hj φ)
      (integrable_mul_test (hc.density.mono_measure (Measure.withDensity_rnDeriv_le _ _)) φ)
  rw [he, add_sub_cancel_right]
  unfold W
  rw [ofDensity_integral]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul])

omit [BorelSpace X] in
theorem Control.upgrade [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hc : Control μ l g ρ j) (h : ρ ≤ σ) :
    Control μ l g σ (acPart ρ σ j) := by
  refine ⟨hc.term, acPart_integrable hc.density, fun φ => ?_⟩
  rw [acPart_integral, Measure.withDensity_rnDeriv_eq ρ σ (Measure.absolutelyContinuous_of_le h)]
  exact hc.tendsto φ

theorem Control.add (hg : Control μ l g ρ j) (hh : Control μ l h ρ k) :
    Control μ l (fun n x => g n x + h n x) ρ (fun x => j x + k x) := by
  refine ⟨fun n => (hg.term n).add (hh.term n), hg.density.add hh.density, fun φ => ?_⟩
  simp_rw [mul_add, integral_add (integrable_mul_test (hg.term _) φ)
    (integrable_mul_test (hh.term _) φ),
    integral_add (integrable_mul_test hg.density φ) (integrable_mul_test hh.density φ)]
  exact (hg.tendsto φ).add (hh.tendsto φ)

omit [BorelSpace X] in
theorem Control.mul (hg : Control μ l g ρ j) (c : ℂ) :
    Control μ l (fun n x => c * g n x) ρ (fun x => c * j x) := by
  refine ⟨fun n => (hg.term n).const_mul _, hg.density.const_mul _, fun φ => ?_⟩
  simp_rw [mul_left_comm (φ _) c, integral_const_mul]
  exact (hg.tendsto φ).const_mul c

omit [BorelSpace X] in
theorem Control.congr (hg : Control μ l g ρ j) (he : ∀ n x, g n x = h n x) :
    Control μ l h ρ j := (funext fun n => funext (he n) : g = h) ▸ hg

theorem Converges.control {f : ℕ → X → ℝ} {ν : FiniteMeasure X}
    (hc : Converges μ f l ν) (hi : ∀ n, Integrable (f n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] f n) :
    Control μ l (fun n x => f n x) ν (fun _ => 1) := by
  refine ⟨fun n => (hi n).ofReal, integrable_const _, fun φ => ?_⟩
  simp only [mul_one]
  exact hc.complex hi hp φ

end IET.Mass
end
