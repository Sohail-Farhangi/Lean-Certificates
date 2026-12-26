module

public import IET.Transport
public import IET.HierarchyStrip

/-!
# Marked changes of time-lattice coordinates

An affine change of phase is constructed from a lattice isomorphism
and a character. Haar preservation and the moving Fourier index are
deduced from this formula.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open MeasureTheory Mixing IET.Boundary

variable {Γ : Type*} [AddCommGroup Γ]

def dualLift (D : Γ ≃+ Γ) : Phase Γ →ₜ* Phase Γ := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  let _ : DiscreteTopology (Multiplicative Γ) := ⟨rfl⟩
  let L : Multiplicative Γ →ₜ* Multiplicative Γ :=
    ⟨D.toAddMonoidHom.toMultiplicative, continuous_of_discreteTopology⟩
  exact PontryaginDual.map L

def phaseMap (D : Γ ≃+ Γ) (ψ : Phase Γ) (χ : Phase Γ) : Phase Γ := ψ * dualLift D χ

theorem phaseMap_continuous (D : Γ ≃+ Γ) (ψ : Phase Γ) : Continuous (phaseMap D ψ) :=
  continuous_const.mul (dualLift D).continuous

theorem wave_phaseMap (D : Γ ≃+ Γ) (ψ χ : Phase Γ) (v : Γ) :
    wave v (phaseMap D ψ χ) = wave v ψ * wave (D v) χ :=
  Circle.coe_mul (dualEvaluation (Multiplicative.ofAdd v) ψ)
    (dualEvaluation (Multiplicative.ofAdd (D v)) χ)

theorem wave_zero (χ : Phase Γ) : wave 0 χ = 1 := by simp [wave, ofAdd_zero]

theorem wave_unit (v : Γ) (χ : Phase Γ) : ‖wave v χ‖ = 1 :=
  Circle.norm_coe (dualEvaluation (Multiplicative.ofAdd v) χ)

theorem wave_pull (D : Γ ≃+ Γ) (ψ χ : Phase Γ) (v : Γ) :
    wave (-v) χ = wave (D.symm v) ψ * wave (-(D.symm v)) (phaseMap D ψ χ) := by
  rw [wave_phaseMap, ← mul_assoc, ← wave_add, add_neg_cancel, wave_zero, one_mul,
    map_neg, AddEquiv.apply_symm_apply]

variable {μ : Measure (Phase Γ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem integral_wave (r : Γ →+ ℝ) (hr : Function.Injective r) (v : Γ) (hv : v ≠ 0) :
    (∫ χ, wave v χ ∂μ) = 0 := by
  classical
  have h := scalar_coefficient μ r hr (-v) 1
  simpa only [coefficient, neg_neg, one_mul, neg_eq_zero, hv, ite_false] using h

theorem phaseMap_preserving [Countable Γ] (r : Γ →+ ℝ) (hr : Function.Injective r)
    (D : Γ ≃+ Γ) (ψ : Phase Γ) : MeasurePreserving (phaseMap D ψ) μ μ := by
  let _ : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable
  have hm := (phaseMap_continuous D ψ).measurable
  refine ⟨hm, eq_of_spectralFourier_eq _ _ ?_⟩
  intro g
  let v := g.toAdd
  change (∫ χ, wave v χ ∂μ.map (phaseMap D ψ)) = ∫ χ, wave v χ ∂μ
  rw [integral_map hm.aemeasurable (wave v).continuous.aestronglyMeasurable]
  by_cases h : v = 0
  · simp only [h, wave_zero]
  · have hd : D v ≠ 0 := fun he => h (D.injective (he.trans (map_zero D).symm))
    simp only [wave_phaseMap, integral_const_mul, integral_wave r hr _ h,
      integral_wave r hr _ hd, mul_zero]

end IET.Hierarchy

end
