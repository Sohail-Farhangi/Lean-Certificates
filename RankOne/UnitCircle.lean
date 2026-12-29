module

public import RankOne.Haar
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From the additive circle to the complex unit circle

The circle parametrization carries normalized additive Haar measure to
normalized multiplicative Haar measure. The induced unitary sends the
first character multiplier to multiplication by the complex coordinate.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

/-- The multiplicative form of the spectral model, with total mass one. -/
abbrev circleMeasure : Measure Circle := Measure.haarMeasure ⊤

/-- Normalization is on the entire compact group. -/
lemma circle_probability : IsProbabilityMeasure circleMeasure :=
  ⟨Measure.haarMeasure_self (K₀:=⊤)⟩

def parametrization : T ≃ᵐ Circle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).toMeasurableEquiv

lemma parametrization_apply (x : T) : parametrization x = x.toCircle :=
  AddCircle.homeomorphCircle_apply _ _

lemma circle_pres : MeasurePreserving parametrization haar circleMeasure := by
  refine ⟨parametrization.measurable,?_⟩
  have : IsProbabilityMeasure circleMeasure := circle_probability
  have : IsProbabilityMeasure (haar.map parametrization) := by
    constructor
    rw [Measure.map_apply parametrization.measurable MeasurableSet.univ,
      preimage_univ,measure_univ]
  have : Measure.IsMulLeftInvariant (haar.map parametrization) := by
    constructor
    intro z
    obtain ⟨u,rfl⟩ := parametrization.surjective z
    have e : (parametrization u * ·) ∘ parametrization = parametrization ∘ (u + ·) := by
      funext x
      simp only [Function.comp_apply,parametrization_apply,AddCircle.toCircle_add]
    rw [Measure.map_map (measurable_const_mul _) parametrization.measurable,
      e,← Measure.map_map parametrization.measurable (measurable_const_add _),
      map_add_left_eq_self]
  have : Measure.IsHaarMeasure (haar.map parametrization) :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
      (by simp) (by simp) (measure_ne_top _ _)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma inverse_pres : MeasurePreserving parametrization.symm circleMeasure haar :=
  MeasurePreserving.symm _ circle_pres

abbrev CircleSpace := Lp ℂ 2 circleMeasure

def pushCircle : K →ₗᵢ[ℂ] CircleSpace :=
  Lp.compMeasurePreservingₗᵢ ℂ _ inverse_pres

lemma push_ae (f : K) :
    pushCircle f =ᵐ[circleMeasure] (fun z ↦ f (parametrization.symm z)) :=
  Lp.coeFn_compMeasurePreserving _ inverse_pres

lemma push_onto : Function.Surjective pushCircle := by
  intro f
  let g : K := Lp.compMeasurePreservingₗᵢ ℂ _ circle_pres f
  refine ⟨g,Lp.ext ?_⟩
  have h : g =ᵐ[haar] (fun x ↦ f (parametrization x)) :=
    Lp.coeFn_compMeasurePreserving _ circle_pres
  filter_upwards [push_ae g,inverse_pres.quasiMeasurePreserving.ae h] with z h₁ h₂
  rw [h₁,h₂,MeasurableEquiv.apply_symm_apply]

def circleEquiv : K ≃ₗᵢ[ℂ] CircleSpace := LinearIsometryEquiv.ofSurjective pushCircle push_onto

lemma circle_multiplier (f : K) :
    circleEquiv (mode 1 f) =ᵐ[circleMeasure]
      (fun z : Circle ↦ (z:ℂ) * circleEquiv f z) := by
  change pushCircle (mode 1 f) =ᵐ[circleMeasure] (fun z : Circle ↦ (z:ℂ) * pushCircle f z)
  filter_upwards [push_ae (mode 1 f),push_ae f,
    inverse_pres.quasiMeasurePreserving.ae (coe_mode 1 f)] with z e₁ e₂ e₃
  rw [e₁,e₂,e₃]
  have h : char 1 (parametrization.symm z) = (z:ℂ) := by
    rw [char,fourier_one,← parametrization_apply,MeasurableEquiv.apply_symm_apply]
  rw [h]

end RankOne
