module

public import IET.ClockTorus

/-!
# The product law in adapted coordinates

A mixed Fourier moment vanishes if the index has a nonzero diffuse
component. Otherwise the index is supported on one coordinate at most.
Consequently the mixed moments factor, and Fourier uniqueness gives a
product of the actual one-dimensional marginal probabilities.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup

variable {Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ] {k : ℕ}
  {e : Δ ≃+ (Fin k → ℤ)} {p : Δ →+ Γ}

/-- Factorization of moments for any law supported in Fourier space
on the adapted subgroup. -/
theorem Adapted.factorization (he : Adapted e p) (μ : Measure (Phase Δ))
    [IsProbabilityMeasure μ] (hz : ∀ x, p x ≠ 0 → (∫ χ, wave x χ ∂μ) = 0) (x : Δ) :
    (∫ χ, wave x χ ∂μ) = ∏ i, ∫ χ, wave (e x i • generator e i) χ ∂μ := by
  by_cases hx : p x = 0
  · by_cases h : ∃ i, e x i ≠ 0
    · obtain ⟨i,hi⟩ := h
      have h0 (j) (hj : j ≠ i) : e x j = 0 := by
        by_contra hn
        exact hj (he x x hx hx j i hn hi)
      have hx' := expansion e x
      rw [Finset.sum_eq_single i] at hx'
      · rw [Finset.prod_eq_single i]
        · rw [hx']
        · intro j _ hj
          simp [h0 j hj,wave_zero]
        · simp
      · intro j _ hj
        simp [h0 j hj]
      · simp
    · push Not at h
      have h0 : x = 0 := e.injective ((funext h).trans (map_zero e).symm)
      simp [h0,wave_zero]
  · have hw : ∃ i, p (e x i • generator e i) ≠ 0 := by
      by_contra! hn
      apply hx
      have h := congrArg p (expansion e x)
      rw [map_sum] at h
      exact h.symm.trans (Finset.sum_eq_zero (fun i _ => hn i))
    obtain ⟨i,hi⟩ := hw
    rw [hz x hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)).symm

variable [MeasurableSpace Circle] [BorelSpace Circle]

theorem Adapted.product [Countable Δ] (he : Adapted e p) (μ : Measure (Phase Δ))
    [IsProbabilityMeasure μ] (hz : ∀ x, p x ≠ 0 → (∫ χ, wave x χ ∂μ) = 0) :
    MeasurePreserving (character e) (Measure.pi (factors e μ)) μ := by
  refine ⟨(character_continuous e).measurable, moment_ext ?_⟩
  intro x
  exact (coordinate_product_moment e μ x).trans (he.factorization μ hz x).symm

variable {G : Type*} [AddCommGroup G] {σ : Measure Frequency}
  {h : ℕ → G →+ ℤ} {ν : Measure (Phase (Full h))} [IsProbabilityMeasure ν]

theorem HasMoments.factors_atomless (m : HasMoments σ h (fullMap h) ν)
    (d : Dichotomy h) (hσ : Rajchman σ) (e : Full h ≃+ (Fin k → ℤ)) (i : Fin k) :
    NullSingletonClass (factors e ν i) :=
  m.coordinate_atomless d hσ _ (generator_ne_zero e i)

theorem HasMoments.product (m : HasMoments σ h (fullMap h) ν)
    (d : Dichotomy h) (hσ : Rajchman σ)
    {e : Full h ≃+ (Fin k → ℤ)} (he : Adapted e (drop h)) :
    MeasurePreserving (character e) (Measure.pi (factors e ν)) ν := by
  let _ := e.injective.countable
  apply he.product
  intro x hx
  obtain ⟨a,rfl⟩ := mk'_surjective (exactRel h) x
  exact m.escaping_moment d hσ a (fun ha => hx ((eq_zero_iff a).mpr ha))

theorem HasMoments.adapted_coordinates [Module.Finite ℤ G]
    (m : HasMoments σ h (fullMap h) ν) (d : Dichotomy h) (hσ : Rajchman σ) :
    ∃ (k : ℕ) (e : Full h ≃+ (Fin k → ℤ)),
      Adapted e (drop h) ∧
      (∀ i, NullSingletonClass (factors e ν i)) ∧
      MeasurePreserving (character e) (Measure.pi (factors e ν)) ν := by
  obtain ⟨k,e,he⟩ := adapted_exists h
  exact ⟨k,e,he,m.factors_atomless d hσ e,m.product d hσ he⟩

/-- A nonzero Laurent polynomial in adapted coordinates is nonzero
almost everywhere for the limiting spectral law. -/
theorem HasMoments.polynomial_unique (m : HasMoments σ h (fullMap h) ν)
    (d : Dichotomy h) (hσ : Rajchman σ)
    {e : Full h ≃+ (Fin k → ℤ)} (he : Adapted e (drop h))
    {q : AddMonoidAlgebra ℂ (Fin k → ℤ)} (hq : q ≠ 0) :
    ∀ᵐ χ ∂ν, evaluation (coords e χ) q ≠ 0 := by
  let _ := m.factors_atomless d hσ e
  have hc : MeasurePreserving (coords e) ν (Measure.pi (factors e ν)) := by
    refine ⟨coords_measurable e, ?_⟩
    conv_lhs => rw [← (m.product d hσ he).map_eq]
    rw [Measure.map_map (coords_measurable e) (character_continuous e).measurable,
      show coords e ∘ character e = id from funext (coords_character e),Measure.map_id]
  exact hc.quasiMeasurePreserving.ae (denominator_ne_zero (factors e ν) hq)

end IET.Clock

end
