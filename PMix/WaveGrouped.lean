module

public import PMix.WaveCounts
public import PMix.WavePair

/-! # A spectral bound without a chosen indexing of the differences -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


variable {X : Type*} [MeasurableSpace X] {m : Measure X} {f D : X → ℝ} {s : Finset ℤ}

theorem grouped_bound (hf : Integrable f m) (hd : Measurable D)
    (hs : ∀ᵐ x ∂m, ∃ d ∈ s, D x = d) (v g : H) (hv : ‖v‖ ≤ 1) (a : ℤ)
    (G : X → ℝ) (he : ∀ᵐ x ∂m, ∀ d : ℤ, D x = d → f x ≠ 0 →
      (G x : ℂ) = matrixEntry U v g (a+d))
    (L : ℝ → ℂ) (hl : ∀ t, L t = ∫ x, phase (t * D x) * f x ∂m) (hb : ∀ t, ‖L t‖ ≤ 1) :
    (∫ x, f x * G x ∂m)^2 ≤ 4 * ∫ t, ‖L t‖ ∂(law U g).restrict (Set.Ioo 0 1) := by
  have hr : L = ray s (counts m D f) :=
    funext fun t ↦ (hl t).trans (counts_ray hf hd hs t).symm
  subst L
  have h := wave_cauchy U _ _ a v g hv hb
  have hc := group_weights hf hd hs (fun d ↦ matrixEntry U v g (a+d))
    (fun x ↦ (G x : ℂ)) (he.mono fun _ hx d _ ↦ hx d)
  rw [hc] at h
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] at h
  exact h

end PMix.Motion
