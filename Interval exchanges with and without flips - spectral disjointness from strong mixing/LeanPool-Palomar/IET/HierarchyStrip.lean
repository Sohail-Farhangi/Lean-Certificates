module

public import IET.StripKernel
public import IET.StripPass
public import IET.BoundaryMatrix

/-!
# Frequency support and the Lebesgue decomposition

A complex measure is given by an integrable density against a positive
finite control measure. Its absolutely continuous component relative to
Haar has density f times the Radon–Nikodym derivative of the control
measure. This component inherits the same strip, even though individual
coefficients of the singular and absolutely continuous parts can cancel.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open MeasureTheory IET.Boundary

variable {Γ d : Type*} [AddCommGroup Γ] {μ ν : Measure (Phase Γ)}

/-- The density of the absolutely continuous component relative to ν. -/
def density (μ ν : Measure (Phase Γ)) (f : Phase Γ → ℂ) (χ : Phase Γ) : ℂ :=
  (μ.rnDeriv ν χ).toReal • f χ

/-- One positive finite control measure can be used for all matrix entries. -/
def densityMatrix (μ ν : Measure (Phase Γ)) (J : Phase Γ → Matrix d d ℂ) (χ : Phase Γ) :
    Matrix d d ℂ := (μ.rnDeriv ν χ).toReal • J χ

variable [IsFiniteMeasure μ]

theorem integrable_density {f : Phase Γ → ℂ} (hf : Integrable f μ) :
    Integrable (density μ ν f) ν :=
  (integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv μ ν)
    (μ.rnDeriv_lt_top ν)).mp (hf.mono_measure (μ.withDensity_rnDeriv_le ν))

theorem coefficient_density (f : Phase Γ → ℂ) (u : Γ) :
    coefficient ν (density μ ν f) u = coefficient (ν.withDensity (μ.rnDeriv ν)) f u := by
  rw [coefficient, coefficient, integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv μ ν) (μ.rnDeriv_lt_top ν)]
  simp only [density, smul_mul_assoc]

variable [Countable Γ] [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]

/-- Inheritance of the strip by the absolutely continuous component.
There is no assumption on a cutoff function or on the time homomorphism. -/
theorem density_strip (r : Γ →+ ℝ) {H : ℝ} (hH : 0 ≤ H)
    {f : Phase Γ → ℂ} (hf : Integrable f μ)
    (hs : ∀ v, H < |r v| → coefficient μ f v = 0) :
    ∀ u, H < |r u| → coefficient ν (density μ ν f) u = 0 := by
  intro u hu
  rw [coefficient_density]
  refine Strip.pass_strip (withDensity_absolutelyContinuous ν (μ.rnDeriv ν))
    (μ.mutuallySingular_singularPart ν) (Strip.cutoffs r) hH
    (f := f) ?_ ?_ u hu
  · rwa [Measure.rnDeriv_add_singularPart]
  · rwa [Measure.rnDeriv_add_singularPart]

/-- The same result entrywise, in the form required for boundary cancellation. -/
theorem densityMatrix_strip (r : Γ →+ ℝ) {H : ℝ} (hH : 0 ≤ H)
    {J : Phase Γ → Matrix d d ℂ} (hi : ∀ i j, Integrable (fun χ => J χ i j) μ)
    (hs : ∀ v, matrixCoeff μ J v ≠ 0 → |r v| ≤ H) :
    ∀ u, matrixCoeff ν (densityMatrix μ ν J) u ≠ 0 → |r u| ≤ H := by
  intro u hu
  by_contra! h
  apply hu
  apply Matrix.ext
  intro i j
  refine density_strip (ν := ν) r hH (hi i j) ?_ u h
  intro v hv
  have hz : matrixCoeff μ J v = 0 := by
    by_contra hn
    exact (not_lt.mpr (hs v hn)) hv
  exact congrArg (fun M : Matrix d d ℂ => M i j) hz

end IET.Hierarchy

end
