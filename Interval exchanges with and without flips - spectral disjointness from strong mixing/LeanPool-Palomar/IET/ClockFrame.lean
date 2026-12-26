module

public import IET.ClockProduct
public import IET.ClockAffine

/-!
# Simultaneous coordinates for the two uses of the phase law

In adapted coordinates the probability is a product of atomless
coordinate laws. In split coordinates it is the product of a twist
law and time Haar. The displayed monomial identity relates precisely
the evaluations used by the two arguments.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup

variable {G : Type*} [AddCommGroup G] {h : ℕ → G →+ ℤ} {r : G →+ ℝ}
  [MeasurableSpace Circle] [BorelSpace Circle]

abbrev TwistSpace (s : Scales h r) := Phase s.project.ker

structure Frame (s : Scales h r) (ν : Measure (Phase (Full h))) where
  k : ℕ
  e : Full h ≃+ (Fin k → ℤ)
  u : Full h ≃+ s.project.ker × Times r
  projection : ∀ x, snd u x = s.project x
  adapted : Adapted e (drop h)
  atomless : ∀ i, NullSingletonClass (factors e ν i)
  circles : MeasurePreserving (character e) (Measure.pi (factors e ν)) ν
  fibres : MeasurePreserving (readPhase u) ν ((marginal u ν).prod (uniform (Times r)))

variable {s : Scales h r} {ν : Measure (Phase (Full h))} {σ : Measure Frequency}

theorem HasMoments.frame [Countable G] [Module.Finite ℤ G] [IsProbabilityMeasure ν]
    (m : HasMoments σ h (fullMap h) ν) (s : Scales h r)
    (d : Dichotomy h) (hσ : Rajchman σ) : Nonempty (Frame s ν) := by
  obtain ⟨k,e,he,ha,hc⟩ := m.adapted_coordinates d hσ
  obtain ⟨u,hu,hp⟩ := time_independence s d hσ m
  exact ⟨⟨k,e,u,hu,he,ha,hc,hp⟩⟩

namespace Frame

omit [BorelSpace Circle]

variable (F : Frame s ν)

abbrev μ := factors F.e ν
abbrev ρ := marginal F.u ν
def gain : G →+ (Fin F.k → ℤ) := F.e.toAddMonoidHom.comp (fullMap h)
def π : (Fin F.k → ℤ) →+ Times r := s.project.comp F.e.symm.toAddMonoidHom
def θ : TwistSpace s →ₜ* Phase (Fin F.k → ℤ) :=
  pull ((fst F.u).comp F.e.symm.toAddMonoidHom)
def w (z : TwistSpace s) := twist (F.θ z)
def T : (Fin F.k → Circle) → TwistSpace s × Phase (Times r) :=
  readPhase F.u ∘ character F.e

theorem gain_surjective : Function.Surjective F.gain :=
  F.e.surjective.comp (mk'_surjective (exactRel h))

theorem gain_eq_zero (a : G) : F.gain a = 0 ↔ a ∈ exactRel h := by
  change F.e (fullMap h a) = 0 ↔ _
  rw [map_eq_zero_iff _ F.e.injective]
  exact eq_zero_iff a

theorem π_gain (a : G) : F.π (F.gain a) = timeMap r a := by
  change s.project (F.e.symm (F.e (fullMap h a))) = _
  rw [F.e.symm_apply_apply,s.project_mk]

theorem time_gain (a : G) : clock r (F.π (F.gain a)) = r a := by rw [F.π_gain,clock_mk]

theorem w_measurable (a : Fin F.k → ℤ) : Measurable (fun z => F.w z a) :=
  ((wave a).continuous.comp F.θ.continuous).measurable

theorem preserving : MeasurePreserving F.T (Measure.pi F.μ)
    (F.ρ.prod (uniform (Times r))) := F.fibres.comp F.circles

theorem nonsingular (E : Set (Fin F.k → Circle)) :
    QuasiMeasurePreserving F.T ((Measure.pi F.μ).restrict E)
      (F.ρ.prod (uniform (Times r))) :=
  F.preserving.quasiMeasurePreserving.mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem eval_split (z : Fin F.k → Circle) (a : Fin F.k → ℤ) :
    evalMonomial z (.ofAdd a) = F.w (F.T z).1 a * wave (F.π a) (F.T z).2 := by
  rw [monomial_character F.e,wave_read F.u,F.projection]
  rfl

theorem gain_eval (z : Fin F.k → Circle) (a : G) :
    evalMonomial z (.ofAdd (F.gain a)) = wave (fullMap h a) (character F.e z) := by
  rw [monomial_character F.e]
  change wave (F.e.symm (F.e (fullMap h a))) _ = _
  rw [F.e.symm_apply_apply]

theorem gain_moments (m : HasMoments σ h (fullMap h) ν) :
    HasMoments σ h F.gain (ν.map (pull F.e.symm.toAddMonoidHom)) := by
  intro a
  rw [integral_map (pull_measurable _).aemeasurable (wave _).continuous.aestronglyMeasurable]
  change Filter.Tendsto _ _ (nhds (∫ χ, wave (F.e.symm (F.e (fullMap h a))) χ ∂ν))
  simp only [F.e.symm_apply_apply]
  exact m a

end Frame

end IET.Clock

end
