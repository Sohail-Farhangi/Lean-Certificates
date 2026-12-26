module

public import Mixing.SpectralTypeDisjointness

/-! # The spectral reduction of Theorem A

The frequency space is the compact dual of the discrete time group.
The band argument works for any countable discrete abelian group.
-/

@[expose] public section

open Filter MeasureTheory Set Mixing
open scoped Mixing Topology InnerProductSpace

namespace IET

variable {G : Type*} [CommGroup G] [Countable G]

def Rajchman (μ : Measure (DiscreteDual G)) : Prop :=
  Tendsto (spectralFourier μ) cofinite (𝓝 0)

variable {μ ν : Measure (DiscreteDual G)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A polynomial weight gives a finite sum of translates of Fourier coefficients. -/
theorem Rajchman.polynomial (h : Rajchman μ)
    {p : C(DiscreteDual G, ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range dualCharacters)) :
    Tendsto (fun g : G => ∫ χ, p χ * dualCharacters g χ ∂μ) cofinite (𝓝 0) := by
  have hi (q : C(DiscreteDual G, ℂ)) (g : G) :
      Integrable (fun χ => q χ * dualCharacters g χ) μ :=
    ((q * dualCharacters g).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    have hinj : Function.Injective (fun g : G => k * g) := fun _ _ e => mul_left_cancel e
    refine (Tendsto.comp h hinj.tendsto_cofinite).congr' (.of_forall fun g => ?_)
    change (∫ χ, dualCharacters (k * g) χ ∂μ) = _
    rw [map_mul]
    rfl
  | zero => simp; exact tendsto_const_nhds
  | add q r _ _ hq hr =>
    simpa only [ContinuousMap.add_apply, add_mul, integral_add (hi q _) (hi r _), add_zero] using
      hq.add hr
  | smul a q _ hq =>
    simpa only [ContinuousMap.smul_apply, smul_mul_assoc, integral_smul, smul_zero] using
      hq.const_smul a

/-- The error of a polynomial approximation in L¹ is uniform in frequency. -/
theorem Rajchman.weight (h : Rajchman μ) (w : DiscreteDual G → ℂ) (hw : Integrable w μ) :
    Tendsto (fun g : G => ∫ χ, w χ * dualCharacters g χ ∂μ) cofinite (𝓝 0) := by
  have hd := (ContinuousMap.toLp_denseRange (p := 1) ℂ μ ℂ ENNReal.one_ne_top).comp
    (denseRange_dualCharacterSpan (G := G)).denseRange_val (ContinuousMap.toLp 1 μ ℂ).continuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨⟨p, hp⟩, he⟩ := Metric.denseRange_iff.mp hd (hw.toL1 w) _ (half_pos hε)
  change dist (hw.toL1 w) (ContinuousMap.toLp 1 μ ℂ p) < ε / 2 at he
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at he
  have herr : (∫ χ, ‖w χ - p χ‖ ∂μ) < ε / 2 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) he
    filter_upwards [Lp.coeFn_sub (hw.toL1 w) (ContinuousMap.toLp 1 μ ℂ p),
      hw.coeFn_toL1, ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ p] with χ hχ h₁ h₂
    rw [hχ, Pi.sub_apply, h₁, h₂]
  filter_upwards [(Metric.tendsto_nhds.mp (h.polynomial hp) _ (half_pos hε))] with g hg
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_eq (add_lt_add ?_ hg) (add_halves ε))
  rw [dist_eq_norm]
  have hwi := hw.mul_bdd (dualCharacters g).continuous.aestronglyMeasurable
    (c := 1) (.of_forall fun χ => le_of_eq (Circle.norm_coe (dualEvaluation g χ)))
  have hpi : Integrable (fun χ => p χ * dualCharacters g χ) μ :=
    ((p * dualCharacters g).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hwi hpi]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_eq_of_lt (integral_congr_ae ?_) herr)
  exact .of_forall fun χ => by
    dsimp only
    rw [← sub_mul, norm_mul, show ‖dualCharacters g χ‖ = 1 from Circle.norm_coe (dualEvaluation g χ), mul_one]

/-- Absolute continuity preserves the Rajchman property. -/
theorem Rajchman.of_ac (h : Rajchman μ) (hν : ν ≪ μ) : Rajchman ν := by
  refine (h.weight _ (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).ofReal).congr'
    (.of_forall fun g => ?_)
  exact integral_rnDeriv_smul (f := fun χ => (dualEvaluation g χ : ℂ)) hν

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- If any vector measure overlaps a Rajchman measure, its absolutely continuous
part gives a nonzero vector with decaying autocorrelation. -/
theorem singular_of_no_rajchman_vector
    (h : ∀ y : H, Tendsto (fun g => ⟪y, U g y⟫_ℂ) cofinite (𝓝 0) → y = 0)
    (x : H) (hν : Rajchman ν) : dualVectorSpectralMeasure U x ⟂ₘ ν := by
  let σ := dualVectorSpectralMeasure U x
  let ω := ν.withDensity (σ.rnDeriv ν)
  have hω : ω ≤ σ := Measure.withDensity_rnDeriv_le σ ν
  let _ : IsFiniteMeasure ω := isFiniteMeasure_of_le σ hω
  have hdec : Rajchman ω := hν.of_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨y, hy⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x ω
    (Measure.absolutelyContinuous_of_le hω)
  have hy0 : y = 0 := by
    apply h
    rw [← hy] at hdec
    exact Tendsto.congr' (.of_forall fun g => spectralFourier_dualVectorSpectralMeasure U y g) hdec
  have hω0 : ω = 0 := by
    rw [← hy, hy0, ← Measure.measure_univ_eq_zero, dualVectorSpectralMeasure_univ]
    simp
  apply Measure.singularPart_eq_self.mp
  have hs : σ.singularPart ν + ω = σ := Measure.singularPart_add_rnDeriv σ ν
  rwa [hω0, add_zero] at hs

omit [IsFiniteMeasure μ] in
theorem maximal_singular_of_no_rajchman_vector [TopologicalSpace.SeparableSpace H]
    (h : ∀ y : H, Tendsto (fun g => ⟪y, U g y⟫_ℂ) cofinite (𝓝 0) → y = 0)
    (hμ : μ ∈ maximalSpectralType U) (hν : Rajchman ν) : μ ⟂ₘ ν := by
  obtain ⟨_, x, _, hx, _⟩ := hμ
  exact (singular_of_no_rajchman_vector U h x hν).mono_ac hx Measure.AbsolutelyContinuous.rfl

end IET
