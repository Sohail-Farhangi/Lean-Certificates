module

public import IET.ClockLaw

/-!
# A product law in split coordinates

The clock vanishes on every stable combination. Thus every moment
with nonzero time coordinate vanishes. Fourier uniqueness now proves
independence of the complementary character and the Haar time phase.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup

variable {G Δ C Γ : Type*} [AddCommGroup G] [AddCommGroup Δ]
  [AddCommGroup C] [AddCommGroup Γ]

theorem pull_measurable (p : G →+ Δ) : Measurable (pull p) :=
  (pull p).continuous.measurable

variable (e : Δ ≃+ C × Γ)

def fst : Δ →+ C := (AddMonoidHom.fst C Γ).comp e.toAddMonoidHom
def snd : Δ →+ Γ := (AddMonoidHom.snd C Γ).comp e.toAddMonoidHom
def inl : C →+ Δ := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl C Γ)
def inr : Γ →+ Δ := e.symm.toAddMonoidHom.comp (AddMonoidHom.inr C Γ)

theorem add_parts (a : Δ) : inl e (fst e a) + inr e (snd e a) = a := by
  change e.symm ((e a).1,0) + e.symm (0,(e a).2) = a
  rw [← map_add]
  simp

def readPhase (χ : Phase Δ) : Phase C × Phase Γ := (pull (inl e) χ,pull (inr e) χ)

def assemble : Phase C × Phase Γ → Phase Δ := combine (fst e) (snd e)

theorem read_measurable : Measurable (readPhase e) :=
  (pull_measurable (inl e)).prodMk (pull_measurable (inr e))

theorem assemble_wave (z : Phase C × Phase Γ) (a : Δ) :
    wave a (assemble e z) = wave (fst e a) z.1 * wave (snd e a) z.2 :=
  combine_wave _ _ _ _

theorem wave_read (χ : Phase Δ) (a : Δ) :
    wave a χ = wave (fst e a) (readPhase e χ).1 * wave (snd e a) (readPhase e χ).2 := by
  change wave a χ = wave (inl e (fst e a)) χ * wave (inr e (snd e a)) χ
  rw [← wave_add, add_parts]

theorem read_assemble (z : Phase C × Phase Γ) : readPhase e (assemble e z) = z := by
  apply Prod.ext
  · apply phase_ext
    intro v
    change wave (inl e v) (assemble e z) = _
    rw [assemble_wave]
    change wave (e (e.symm (v,0))).1 z.1 * wave (e (e.symm (v,0))).2 z.2 = _
    simp [wave_zero]
  · apply phase_ext
    intro v
    change wave (inr e v) (assemble e z) = _
    rw [assemble_wave]
    change wave (e (e.symm (0,v))).1 z.1 * wave (e (e.symm (0,v))).2 z.2 = _
    simp [wave_zero]

theorem assemble_read (χ : Phase Δ) : assemble e (readPhase e χ) = χ :=
  phase_ext fun a => (assemble_wave e _ a).trans (wave_read e χ a).symm

def marginal (ν : Measure (Phase Δ)) : Measure (Phase C) := ν.map (pull (inl e))

instance marginal_probability (ν : Measure (Phase Δ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (marginal e ν) := by unfold marginal; infer_instance

theorem marginal_moment (ν : Measure (Phase Δ)) (a : C) :
    (∫ χ, wave a χ ∂marginal e ν) = ∫ χ, wave (inl e a) χ ∂ν := by
  rw [marginal, integral_map (pull_measurable _).aemeasurable
    (wave a).continuous.aestronglyMeasurable]
  rfl

variable [Countable Δ] [Module.Free ℤ Γ]

theorem product_law (ν : Measure (Phase Δ)) [IsProbabilityMeasure ν]
    (hzero : ∀ a, snd e a ≠ 0 → (∫ χ, wave a χ ∂ν) = 0) :
    ν = ((marginal e ν).prod (uniform Γ)).map (assemble e) := by
  apply moment_ext
  intro a
  rw [assemble,combine_moment,marginal_moment]
  by_cases ha : snd e a = 0
  · have he := add_parts e a
    rw [ha,map_zero,add_zero] at he
    simp [he,ha,wave_zero]
  · rw [hzero a ha,haar_moment _ _ ha,mul_zero]

theorem split_preserving (ν : Measure (Phase Δ)) [IsProbabilityMeasure ν]
    (hzero : ∀ a, snd e a ≠ 0 → (∫ χ, wave a χ ∂ν) = 0) :
    MeasurePreserving (readPhase e) ν ((marginal e ν).prod (uniform Γ)) := by
  refine ⟨read_measurable e, ?_⟩
  conv_lhs => rw [product_law e ν hzero]
  rw [Measure.map_map (read_measurable e) (show Measurable (assemble e) from
    combine_measurable _ _), show readPhase e ∘ assemble e = id from funext (read_assemble e),
    Measure.map_id]

variable {σ : Measure Frequency} {h : ℕ → G →+ ℤ} {π : G →+ Δ}
  {ν : Measure (Phase Δ)} [IsProbabilityMeasure ν]

theorem HasMoments.split_preserving (m : HasMoments σ h π ν) (d : Dichotomy h)
    (hσ : Rajchman σ) (hp : Function.Surjective π)
    (he : ∀ a : stable h, snd e (π a.val) = 0) :
    MeasurePreserving (readPhase e) ν ((marginal e ν).prod (uniform Γ)) := by
  apply Clock.split_preserving
  intro x hx
  obtain ⟨a,rfl⟩ := hp x
  exact m.escaping_moment d hσ a (fun ha => hx (he ⟨a,ha⟩))

theorem time_independence [Countable G] [Module.Finite ℤ G]
    {r : G →+ ℝ} (s : Scales h r) (d : Dichotomy h)
    (hσ : Rajchman σ) {μ : Measure (Phase (Full h))} [IsProbabilityMeasure μ]
    (m : HasMoments σ h (fullMap h) μ) :
    ∃ e : Full h ≃+ s.project.ker × Times r,
      (∀ x, snd e x = s.project x) ∧
      MeasurePreserving (readPhase e) μ ((marginal e μ).prod (uniform (Times r))) := by
  let _ : Countable (Full h) := (mk'_surjective (exactRel h)).countable
  let _ := (clock_saturated r).free
  obtain ⟨i,hi⟩ := s.splitting
  refine ⟨i,hi,m.split_preserving i d hσ (mk'_surjective _) ?_⟩
  intro a
  change (i _).2 = 0
  rw [hi,s.project_mk]
  exact (eq_zero_iff _).mpr (s.stable_le a.property)

end IET.Clock

end
