/-
The vector argument is adapted from Sohail Farhangi, Mixing.SpectralTypeDisjointness
(Apache 2.0), keeping the direction that requires no maximality hypotheses.
-/
module
public import Witness.Generation
public import Mixing.SpectralTypeDisjointness

@[expose] public section
noncomputable section
namespace Witness
open Mixing MeasureTheory Filter
open scoped InnerProductSpace
variable {S : Set ℕ} {X : Type*} [MeasurableSpace X] {T : System ZZ X}
  {V : Lp ℂ 2 T.measure ≃ₗᵢ[ℂ] Lp ℂ 2 T.measure}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem Equation14.reduced (h : Equation14 T.koopmanRep V S) (hs : UnboundedTimes S)
    (W : Rep K) (hw : IsStronglyMixing W) : SpectrallyDisjoint T.koopmanZeroRep W := by
  have _ := hs.neBot
  let q := Ultrafilter.of (times S)
  have hq : (q : Filter ZZ) ≤ times S := Ultrafilter.of_le _
  have hsub : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ => rfl
  refine spectrallyDisjoint_of_ultrafilterOperator_injective T.koopmanZeroRep W q ?_
    ((isStronglyMixing_iff_isUMixing_free W).mp hw q (hq.trans inf_le_left))
  intro x y he
  apply Subtype.ext
  apply h.injective hq
  exact (hsub.ultrafilter q x).symm.trans ((congrArg (meanZero T.measure).subtypeL he).trans
    (hsub.ultrafilter q y))

instance zz_countable : Countable ZZ := (Multiplicative.toAdd (α := ℤ)).injective.countable

theorem vector_singular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : Rep H} {V : Rep K} (hd : SpectrallyDisjoint U V) (x : H) (y : K) :
    dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y := by
  by_contra hn
  let μ := dualVectorSpectralMeasure U x
  let ν := dualVectorSpectralMeasure V y
  let γ := ν.withDensity (μ.rnDeriv ν)
  have hγU : γ ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  let _ : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγU
  have hγV : γ ≪ ν := withDensity_absolutelyContinuous _ _
  have hγ : γ ≠ 0 := by
    intro h0
    have h := Measure.singularPart_add_rnDeriv μ ν
    change μ.singularPart ν + γ = μ at h
    rw [h0, add_zero] at h
    exact hn ((Measure.singularPart_eq_self).mp h)
  obtain ⟨u, hu⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x γ (Measure.absolutelyContinuous_of_le hγU)
  obtain ⟨v, hv⟩ := exists_dualVectorSpectralMeasure_eq_of_ac V y γ hγV
  have hu' : u ≠ 0 := by
    intro h0
    apply hγ
    rw [← hu, h0, ← Measure.measure_univ_eq_zero, dualVectorSpectralMeasure_univ]
    simp
  have hCoeff (g : ZZ) : ⟪u, U g u⟫_ℂ = ⟪v, V g v⟫_ℂ := by
    rw [← spectralFourier_dualVectorSpectralMeasure, ← spectralFourier_dualVectorSpectralMeasure, hu, hv]
  exact (not_spectrallyDisjoint_of_equal_diagonal_coefficients U V u v hu' hCoeff) hd

theorem Equation14.singular (h : Equation14 T.koopmanRep V S) (hs : UnboundedTimes S)
    (W : Rep K) (hw : IsStronglyMixing W) :
    ∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν := by
  rintro μ ⟨_,x,_,hx,_⟩ ν ⟨_,y,_,hy,_⟩
  exact (vector_singular (h.reduced hs W hw) x y).mono_ac hx hy
end Witness
