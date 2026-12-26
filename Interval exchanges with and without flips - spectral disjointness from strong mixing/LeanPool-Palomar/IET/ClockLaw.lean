module

public import IET.ClockDual

/-!
# The probability law of the limiting phase

We construct the law explicitly, as a Haar extension of the spectral
character prescribed on the finite locus. Uniqueness follows from the
spectral moments. In particular no choice of splitting affects the law.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup
open scoped Topology

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ]
  {σ : Measure Frequency} {h : ℕ → G →+ ℤ}
  {π : G →+ Δ} {ν : Measure (Phase Δ)}

theorem Rajchman_escape (hσ : Rajchman σ) {x : ℕ → ℤ} (hx : Tendsto x atTop cofinite) :
    Tendsto (fun n => spectralFourier σ (.ofAdd (x n))) atTop (𝓝 0) :=
  hσ.comp (Multiplicative.ofAdd.injective.tendsto_cofinite.comp hx)

theorem HasMoments.stable_moment (m : HasMoments σ h π ν) (a : stable h) :
    (∫ χ, wave (π a.val) χ ∂ν) = spectralFourier σ (.ofAdd (height h a)) := by
  apply tendsto_nhds_unique (m a.val)
  apply tendsto_const_nhds.congr'
  filter_upwards [height_spec h a] with n hn
  rw [hn]

theorem HasMoments.escaping_moment (m : HasMoments σ h π ν) (d : Dichotomy h)
    (hσ : Rajchman σ) (a : G) (ha : a ∉ stable h) :
    (∫ χ, wave (π a) χ ∂ν) = 0 :=
  tendsto_nhds_unique (m a) (Rajchman_escape hσ (d.escape ha))

theorem HasMoments.unique [Countable Δ] {ν' : Measure (Phase Δ)}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (m : HasMoments σ h π ν)
    (m' : HasMoments σ h π ν') (hp : Function.Surjective π) : ν = ν' := by
  apply moment_ext
  intro a
  obtain ⟨b,rfl⟩ := hp a
  exact tendsto_nhds_unique (m b) (m' b)

/-- Translation by any character killing all stable combinations
preserves the entire law. -/
theorem HasMoments.invariant [Countable Δ] [IsFiniteMeasure ν]
    (m : HasMoments σ h π ν) (d : Dichotomy h) (hσ : Rajchman σ)
    (hp : Function.Surjective π) (ψ : Phase Δ)
    (hψ : ∀ a : stable h, wave (π a.val) ψ = 1) :
    MeasurePreserving (ψ * ·) ν ν := by
  have hm : Measurable ((ψ * ·) : Phase Δ → Phase Δ) :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hm, moment_ext ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := hp x
  rw [integral_map hm.aemeasurable (wave (π a)).continuous.aestronglyMeasurable]
  simp only [wave_mul,integral_const_mul]
  by_cases ha : a ∈ stable h
  · rw [show wave (π a) ψ = 1 from hψ ⟨a,ha⟩, one_mul]
  · rw [m.escaping_moment d hσ _ ha, mul_zero]

variable [Countable G] [Module.Finite ℤ G]

/-- A choice of extension t gives an explicit probability on the full
torus. Its construction takes a pair of independent phases with laws
σ and Haar on the dual of G/L. -/
def extensionLaw (σ : Measure Frequency) (h : ℕ → G →+ ℤ)
    (t : Full h →+ ℤ) : Measure (Phase (Full h)) :=
  (σ.prod (uniform (Diffuse h))).map (combine t (drop h))

instance extensionLaw_probability [IsProbabilityMeasure σ] (t : Full h →+ ℤ) :
    IsProbabilityMeasure (extensionLaw σ h t) := by
  unfold extensionLaw
  infer_instance

theorem extensionLaw_moments [IsProbabilityMeasure σ] (t : Full h →+ ℤ)
    (ht : ∀ a : stable h, t (fullMap h a.val) = height h a)
    (hσ : Rajchman σ) (d : Dichotomy h) :
    HasMoments σ h (fullMap h) (extensionLaw σ h t) := by
  let _ : Countable (Full h) := (mk'_surjective (exactRel h)).countable
  let _ := (stable_saturated h).free
  intro a
  rw [extensionLaw, combine_moment, drop_mk]
  by_cases ha : a ∈ stable h
  · let b : stable h := ⟨a,ha⟩
    rw [show diffuseMap h a = 0 from (eq_zero_iff a).mpr ha,
      show t (fullMap h a) = height h b from ht b]
    simp only [wave_zero,integral_const,probReal_univ,one_smul,mul_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [height_spec h b] with n hn
    exact congrArg (fun k => spectralFourier σ (.ofAdd k)) hn.symm
  · have hx : diffuseMap h a ≠ 0 := fun he => ha ((eq_zero_iff a).mp he)
    rw [haar_moment _ _ hx, mul_zero]
    exact Rajchman_escape hσ (d.escape ha)

theorem law_exists [IsProbabilityMeasure σ] (hσ : Rajchman σ) (d : Dichotomy h) :
    ∃ ν : Measure (Phase (Full h)), IsProbabilityMeasure ν ∧
      HasMoments σ h (fullMap h) ν := by
  obtain ⟨t,ht⟩ := extension_exists h
  exact ⟨extensionLaw σ h t, inferInstance, extensionLaw_moments t ht hσ d⟩

theorem extract_law [IsProbabilityMeasure σ] (hσ : Rajchman σ) (h : ℕ → G →+ ℤ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Dichotomy (h ∘ s) ∧
      ∃ ν : Measure (Phase (Full (h ∘ s))), IsProbabilityMeasure ν ∧
        HasMoments σ (h ∘ s) (fullMap (h ∘ s)) ν := by
  obtain ⟨s,hs,d⟩ := extract h
  exact ⟨s,hs,d,law_exists hσ d⟩

end IET.Clock

end
