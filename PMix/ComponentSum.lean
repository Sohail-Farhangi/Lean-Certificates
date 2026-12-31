module

public import PMix.ObservationTest

/-! # Summable mean errors are summable on almost every orbit -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

open scoped ENNReal
theorem summable_ae {F : ℕ → X → ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hp : ∀ n x, 0 ≤ F n x)
    (hs : Summable (fun n ↦ ∫ x, F n x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun n ↦ F n x) := by
  have hm (n) := (hi n).aemeasurable.ennreal_ofReal
  have he : ∫⁻ x, (∑' n, ENNReal.ofReal (F n x)) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    rw [show (∑' n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) =
      ∑' n, ENNReal.ofReal (∫ x, F n x ∂μ) from tsum_congr fun n ↦
        (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))).symm]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) he] with x hx
  simpa only [ENNReal.toReal_ofReal (hp _ x)] using ENNReal.summable_toReal hx.ne

end PMix.Components
