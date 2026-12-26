module

public import IET.ClockTransport

/-!
# Base and affine fibre maps

In arbitrary splittings of source and target the new twist depends only
on the old twist. The new time character is obtained by a linear change
of coordinates and a twist-dependent translation.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup

variable {Δ Δ' C C' Γ Γ' : Type*} [AddCommGroup Δ] [AddCommGroup Δ']
    [AddCommGroup C] [AddCommGroup C'] [AddCommGroup Γ] [AddCommGroup Γ']

def affine (D : Γ' ≃+ Γ) (ψ : Phase Γ') (χ : Phase Γ) : Phase Γ' :=
  ψ * pull D.toAddMonoidHom χ

theorem affine_marked (D : Γ ≃+ Γ) (ψ χ : Phase Γ) :
    affine D ψ χ = phaseMap D ψ χ := rfl

theorem wave_affine (D : Γ' ≃+ Γ) (ψ : Phase Γ') (χ : Phase Γ) (a : Γ') :
    wave a (affine D ψ χ) = wave a ψ * wave (D a) χ := wave_mul _ _ _

theorem affine_preserving [Countable Γ'] [Module.Free ℤ Γ] [Module.Free ℤ Γ']
    (D : Γ' ≃+ Γ) (ψ : Phase Γ') :
    MeasurePreserving (affine D ψ) (uniform Γ) (uniform Γ') := by
  have hm : Measurable (affine D ψ) :=
    (continuous_const.mul (pull D.toAddMonoidHom).continuous).measurable
  refine ⟨hm, moment_ext ?_⟩
  intro a
  rw [integral_map hm.aemeasurable (wave a).continuous.aestronglyMeasurable]
  simp only [wave_affine,integral_const_mul]
  by_cases ha : a = 0
  · simp [ha,wave_zero]
  · have hn : D a ≠ 0 := fun he => ha (D.injective (he.trans (map_zero D).symm))
    rw [haar_moment _ _ ha,haar_moment _ _ hn,mul_zero]

variable (e : Δ ≃+ C × Γ) (f : Δ' ≃+ C' × Γ') (P : Δ' ≃+ Δ)

def twistMap : Phase C →ₜ* Phase C' :=
  pull ((fst e).comp (P.toAddMonoidHom.comp (inl f)))

def offset : Phase C →ₜ* Phase Γ' :=
  pull ((fst e).comp (P.toAddMonoidHom.comp (inr f)))

theorem read_transport (D : Γ' ≃+ Γ) (h : ∀ a, snd e (P a) = D (snd f a))
    (z : Phase C) (χ : Phase Γ) :
    readPhase f (pull P.toAddMonoidHom (assemble e (z,χ))) =
      (twistMap e f P z, affine D (offset e f P z) χ) := by
  apply Prod.ext
  · apply phase_ext
    intro a
    change wave (P (inl f a)) (assemble e (z,χ)) = wave (fst e (P (inl f a))) z
    rw [assemble_wave,h]
    have hz : snd f (inl f a) = 0 := congrArg Prod.snd (f.apply_symm_apply (a,0))
    rw [hz,map_zero,wave_zero,mul_one]
  · apply phase_ext
    intro a
    change wave (P (inr f a)) (assemble e (z,χ)) = wave a (affine D (offset e f P z) χ)
    rw [assemble_wave,wave_affine,h]
    have hz : snd f (inr f a) = a := congrArg Prod.snd (f.apply_symm_apply (0,a))
    rw [hz]
    rfl

theorem twist_preserving {μ : Measure (Phase Δ)} {ν : Measure (Phase Δ')}
    (D : Γ' ≃+ Γ) (h : ∀ a, snd e (P a) = D (snd f a))
    (hP : MeasurePreserving (pull P.toAddMonoidHom) μ ν) :
    MeasurePreserving (twistMap e f P) (marginal e μ) (marginal f ν) := by
  have hm : Measurable (twistMap e f P) := (twistMap e f P).continuous.measurable
  refine ⟨hm,?_⟩
  have he : twistMap e f P ∘ pull (inl e) = pull (inl f) ∘ pull P.toAddMonoidHom := by
    funext χ
    have ht := congrArg Prod.fst (read_transport e f P D h (readPhase e χ).1 (readPhase e χ).2)
    rw [Prod.mk.eta,assemble_read] at ht
    exact ht.symm
  rw [marginal,marginal,← hP.map_eq,Measure.map_map hm (pull_measurable _),
    Measure.map_map (pull_measurable _) hP.measurable,he]

end IET.Clock

end
