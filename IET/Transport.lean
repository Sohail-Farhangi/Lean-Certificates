module
public import IET.Delta

/-! # Transport of the trace on a marked torus -/

@[expose] public section
open Filter MeasureTheory
open scoped Topology

namespace IET.Boundary

variable {Γ Δ d : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [Fintype d]
    {μ : Measure (Phase Γ)}

/-- The change of variables in one marked fibre, with an arbitrary affine
phase. The inverse image index v is characterized by the character equation. -/
theorem affine_trace (π : Δ →+ Γ) (w : Δ → ℂ) (L : Δ → Matrix d d ℂ)
    (hL : (Function.support L).Finite) (J : Phase Γ → Matrix d d ℂ)
    (hi : ∀ i k, Integrable (fun χ => J χ i k) μ)
    (F : Phase Γ → ℂ) (hF : Integrable F μ)
    (φ : Phase Γ → Phase Γ) (hφ : MeasurePreserving φ μ μ)
    (ht : ∀ᵐ χ ∂μ, (laurent π w L χ * J χ).trace = F (φ χ))
    (u v : Γ) (z : ℂ)
    (hz : ∀ χ, wave (-u) χ = z * wave (-v) (φ χ)) :
    (∑ᶠ a, w a * (L a * matrixCoeff μ J (u - π a)).trace) =
      z * coefficient μ F v := by
  have he := coefficient_expand π w (fun χ => traceTest (J χ)) (integrable_traceTest hi)
    (fun a => traceTest (matrixCoeff μ J a)) (coefficient_traceTest hi) L hL u
  refine he.symm.trans ?_
  have hm := integral_map (μ := μ) hφ.measurable.aemeasurable
    (f := fun χ => F χ * wave (-v) χ) (by
      rw [hφ.map_eq]
      exact (integrable_test hF (wave (-v))).aestronglyMeasurable)
  rw [hφ.map_eq] at hm
  rw [coefficient, coefficient, hm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht] with χ hχ
  rw [expand_eq_apply _ _ _ _ hL, hz]
  change (laurent π w L χ * J χ).trace * _ = _
  rw [hχ]
  ring

end IET.Boundary
