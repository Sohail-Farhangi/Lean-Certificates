module

public import IET.ClockPhase
public import IET.ClockLattice
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Dual maps and Haar probabilities on lattice tori
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy
open scoped Topology

variable {G Δ Γ : Type*} [AddCommGroup G] [AddCommGroup Δ] [AddCommGroup Γ]

/-- Contravariant transport of characters. -/
def pull (π : Δ →+ Γ) : Phase Γ →ₜ* Phase Δ := by
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  let _ : DiscreteTopology (Multiplicative Δ) := ⟨rfl⟩
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  let L : Multiplicative Δ →ₜ* Multiplicative Γ :=
    ⟨π.toMultiplicative, continuous_of_discreteTopology⟩
  exact PontryaginDual.map L

theorem wave_pull (π : Δ →+ Γ) (χ : Phase Γ) (v : Δ) :
    wave v (pull π χ) = wave (π v) χ := rfl

theorem wave_mul (χ ψ : Phase Δ) (v : Δ) :
    wave v (χ * ψ) = wave v χ * wave v ψ :=
  Circle.coe_mul (dualEvaluation (Multiplicative.ofAdd v) χ) (dualEvaluation (Multiplicative.ofAdd v) ψ)

theorem phase_ext {χ ψ : Phase Δ} (he : ∀ v, wave v χ = wave v ψ) : χ = ψ := by
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  apply ContinuousMonoidHom.ext
  intro v
  exact Subtype.ext (he v.toAdd)

/-- The Haar probability, normalized using the whole compact space. -/
def uniform (Δ : Type*) [AddCommGroup Δ] : Measure (Phase Δ) := Measure.haarMeasure ⊤

instance uniform_invariant : (uniform Δ).IsMulLeftInvariant := by
  unfold uniform
  infer_instance

instance uniform_probability : IsProbabilityMeasure (uniform Δ) where
  measure_univ := Measure.haarMeasure_self

/-- Freeness gives a character separating a nonzero element: take an
integer coordinate in which it is nonzero and use an integer character. -/
theorem separates [Module.Free ℤ Δ] (a : Δ) (ha : a ≠ 0) :
    ∃ χ : Phase Δ, wave a χ ≠ 1 := by
  let B := Module.Free.chooseBasis ℤ Δ
  have he : ∃ i, B.repr a i ≠ 0 := by
    by_contra! hn
    apply ha
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext hn
  obtain ⟨i,hi⟩ := he
  let p : Δ →+ ℤ := (B.coord i).toAddMonoidHom
  obtain ⟨ψ,hψ⟩ := intDual_separates (.ofAdd (p a)) (fun h => hi
    (congrArg Multiplicative.toAdd h))
  exact ⟨pull p ψ, hψ⟩

theorem haar_moment [Module.Free ℤ Δ] (μ : Measure (Phase Δ)) [μ.IsMulLeftInvariant]
    (a : Δ) (ha : a ≠ 0) : (∫ χ, wave a χ ∂μ) = 0 := by
  obtain ⟨ψ,hψ⟩ := separates a ha
  have he : wave a ψ * (∫ χ, wave a χ ∂μ) = ∫ χ, wave a χ ∂μ := by
    rw [← integral_const_mul]
    simpa only [wave_mul] using integral_mul_left_eq_self (μ := μ)
      (fun χ => wave a χ) ψ
  by_contra hn
  exact hψ (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

/-- Form a character from two independent components. -/
def combine (l : Δ →+ G) (p : Δ →+ Γ) (x : Phase G × Phase Γ) : Phase Δ :=
  pull l x.1 * pull p x.2

theorem combine_measurable [Countable Δ] (l : Δ →+ G) (p : Δ →+ Γ) :
    Measurable (combine l p) := by
  let _ : Countable (Multiplicative Δ) := Multiplicative.ofAdd.surjective.countable
  exact ((pull l).continuous.measurable.comp measurable_fst).mul
    ((pull p).continuous.measurable.comp measurable_snd)

theorem combine_wave (l : Δ →+ G) (p : Δ →+ Γ) (x : Phase G × Phase Γ) (a : Δ) :
    wave a (combine l p x) = wave (l a) x.1 * wave (p a) x.2 :=
  wave_mul _ _ _

theorem combine_moment [Countable Δ] (l : Δ →+ G) (p : Δ →+ Γ)
    (μ : Measure (Phase G)) (ν : Measure (Phase Γ)) [SFinite μ] [SFinite ν] (a : Δ) :
    (∫ χ, wave a χ ∂(μ.prod ν).map (combine l p)) =
      (∫ χ, wave (l a) χ ∂μ) * (∫ χ, wave (p a) χ ∂ν) := by
  rw [integral_map (combine_measurable l p).aemeasurable (wave a).continuous.aestronglyMeasurable]
  exact integral_prod_mul (wave (l a)) (wave (p a))

theorem moment_ext [Countable Δ] {μ ν : Measure (Phase Δ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ a, (∫ χ, wave a χ ∂μ) = ∫ χ, wave a χ ∂ν) : μ = ν := by
  let _ : Countable (Multiplicative Δ) := Multiplicative.ofAdd.surjective.countable
  exact eq_of_spectralFourier_eq μ ν fun g => h g.toAdd

end IET.Clock

end
