module

public import Mixing.CyclicL2
public import Mixing.SpectralMeasureSubmodule
public import Mathlib.MeasureTheory.Measure.Real

/-! # Localizing an actual vector spectral measure

The normalization is the one from the earlier spectral certificate. On
the representation spectrum, multiplication of a vector by a continuous
spectral multiplier bounded by R on E costs at most R² in measure on E.
Only the pointwise bound on E is imposed, not a bound on its closure.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Mixing
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace PMix.Tower

private theorem local_weight {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    {g : X → ℝ} (hg : Continuous g)
    (ht : ∀ f : C(X,ℝ), 0 ≤ f → ∫ x, f x ∂μ = ∫ x, f x * g x ∂ν)
    {E : Set X} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ E, g z ≤ c) : μ.real E ≤ c * ν.real E := by
  by_contra! hbad
  have hl := (ENNReal.ofReal_lt_iff_lt_toReal
    (mul_nonneg hc measureReal_nonneg) (measure_ne_top μ E)).mpr hbad
  obtain ⟨K,hK,hcpt,hlt⟩ := hE.exists_lt_isCompact_of_ne_top (measure_ne_top μ E) hl
  have hk : c * ν.real E < μ.real K := (ENNReal.ofReal_lt_iff_lt_toReal
    (mul_nonneg hc measureReal_nonneg) (measure_ne_top μ K)).mp hlt
  let d := c + (μ.real K - c * ν.real E) / (ν.real E + 1)
  have hpos : 0 < ν.real E + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hd : c < d := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hk) hpos)
  have hd' := hc.trans_lt hd
  have hm : ν.real E < μ.real K / d := by
    rw [lt_div_iff₀ hd']
    have he : (d-c) * (ν.real E + 1) = μ.real K - c * ν.real E := by
      unfold d
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hpos.ne']
    linarith only [he,hd]
  obtain ⟨U,he,ho,hu⟩ := E.exists_isOpen_lt_of_lt _
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν E)).mpr hm)
  have hu' : ν.real U < μ.real K / d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν U)).mp hu
  have hsub : K ⊆ U ∩ {x | g x < d} := fun x hx ↦
    ⟨he (hK hx),(h x (hK hx)).trans_lt hd⟩
  obtain ⟨f,hf,_,hts,hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hcpt
      (ho.inter (isOpen_lt hg continuous_const)) hsub
  have hlow : μ.real K ≤ ∫ x, f x ∂μ := by
    rw [← integral_indicator_one hcpt.measurableSet]
    apply integral_mono ((integrable_const _).indicator hcpt.measurableSet)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, show f x = 1 from hf hx]
      exact le_rfl
    rw [indicator_of_notMem hx]
    exact (hb x).1
  rw [ht f (fun x ↦ (hb x).1)] at hlow
  have hhigh : (∫ x, f x * g x ∂ν) ≤ ∫ x, U.indicator (fun _ ↦ d) x ∂ν := by
    apply integral_mono ((f.continuous.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_const _).indicator ho.measurableSet)
    intro x
    change f x * g x ≤ U.indicator (fun _ ↦ d) x
    by_cases hx : x ∈ Function.support f
    · have hx' := hts (subset_tsupport f hx)
      rw [indicator_of_mem hx'.1]
      exact (mul_le_mul_of_nonneg_left (le_of_lt hx'.2) (hb x).1).trans
        (mul_le_of_le_one_left hd'.le (hb x).2)
    rw [Function.notMem_support.mp hx,zero_mul]
    exact indicator_nonneg (fun _ _ ↦ hd'.le) _
  rw [integral_indicator_const d ho.measurableSet, smul_eq_mul] at hhigh
  exact ((lt_div_iff₀ hd').mp hu').not_ge (hlow.trans hhigh)

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (U : G →* (H ≃ₗᵢ[ℂ] H))

theorem multiplier_energy (x : H) (p : C(RepresentationSpectrum U,ℂ)) :
    ‖spectralCalculus U p x‖^2 = ∫ z, ‖p z‖^2 ∂vectorSpectralMeasure U x := by
  have h := spectralVectorLinear_inner U x p p
  have he : ⟪spectralCalculus U p x, spectralCalculus U p x⟫_ℂ =
      ∫ z, ↑(‖p z‖^2 : ℝ) ∂vectorSpectralMeasure U x := by
    refine h.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
    change p z * conj (p z) = ↑(‖p z‖^2 : ℝ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_self_eq_norm_sq_to_K] at he
  change (‖spectralCalculus U p x‖ : ℂ)^2 =
    ∫ z, ↑(‖p z‖^2 : ℝ) ∂vectorSpectralMeasure U x at he
  rw [← Complex.ofReal_pow, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

set_option maxHeartbeats 1200000 in
theorem multiplier_upper (x : H) (p : C(RepresentationSpectrum U,ℂ))
    {E : Set (RepresentationSpectrum U)} (hE : MeasurableSet E)
    {R : ℝ} (hp : ∀ z ∈ E, ‖p z‖ ≤ R) :
    (vectorSpectralMeasure U (spectralCalculus U p x)).real E ≤
      R^2 * (vectorSpectralMeasure U x).real E := by
  refine local_weight (p.continuous.norm.pow 2) ?_ hE (sq_nonneg R)
    (fun z hz ↦ pow_le_pow_left₀ (norm_nonneg _) (hp z hz) 2)
  intro f hf
  let r : C(RepresentationSpectrum U,ℝ) := ⟨fun z ↦ Real.sqrt (f z),
    Real.continuous_sqrt.comp f.continuous⟩
  rw [integral_vectorSpectralMeasure_eq_sqrt_norm U _ f hf]
  change ‖(spectralCalculus U (complexify r) * spectralCalculus U p) x‖^2 = _
  rw [← map_mul,multiplier_energy]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  change ‖(Real.sqrt (f z) : ℂ) * p z‖^2 = f z * ‖p z‖^2
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (show 0 ≤ f z from hf z)]

theorem multiplier_lower (x : H) (p : C(RepresentationSpectrum U,ℂ))
    {E : Set (RepresentationSpectrum U)} (hE : MeasurableSet E)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ z ∈ E, r ≤ ‖p z‖) :
    r^2 * (vectorSpectralMeasure U x).real E ≤ ‖spectralCalculus U p x‖^2 := by
  rw [multiplier_energy]
  have hi := (p.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (μ := vectorSpectralMeasure U x) (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_ge_of_const_le_real hE (measure_ne_top _ _)
    (fun z hz ↦ pow_le_pow_left₀ hr (hp z hz) 2) hi.integrableOn).trans ?_
  exact setIntegral_le_integral hi (.of_forall fun _ ↦ sq_nonneg _)

end PMix.Tower
