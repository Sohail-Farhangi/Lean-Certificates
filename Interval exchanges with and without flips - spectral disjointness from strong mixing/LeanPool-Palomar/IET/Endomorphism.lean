module

public import IET.Spectral
public import IET.Koopman
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Strongly mixing endomorphisms

No inverse is assumed. Mixing of measurable sets first gives the correlation
limit on indicators and then on all of L² by continuity in each variable.
A finite positive measure on the frequency space is Rajchman if its
positive-time coefficients tend to zero: negative coefficients are their
complex conjugates.
-/

@[expose] public section

open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology ComplexConjugate

namespace IET

theorem spectralFourier_inv (ν : Measure Frequency) (g : Time) :
    spectralFourier ν g⁻¹ = conj (spectralFourier ν g) := by
  change (∫ χ, dualCharacters g⁻¹ χ ∂ν) = conj (∫ χ, dualCharacters g χ ∂ν)
  rw [← dualCharacters_star, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ => rfl)

theorem tendsto_natAbs_time :
    Tendsto (fun g : Time => g.toAdd.natAbs) cofinite atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have hf := (Set.finite_Icc (-(N : ℤ)) N).image Multiplicative.ofAdd
  filter_upwards [hf.eventually_cofinite_notMem] with g hg
  by_contra! h
  apply hg
  exact ⟨g.toAdd, Set.mem_Icc.mpr (by omega), rfl⟩

theorem rajchman_of_positive_time {ν : Measure Frequency}
    (hpos : Tendsto (fun n : ℕ => spectralFourier ν (Multiplicative.ofAdd (n : ℤ)))
      atTop (𝓝 0)) : Rajchman ν := by
  rw [Rajchman, tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_zero_iff_norm_tendsto_zero.mp hpos).comp tendsto_natAbs_time).congr'
    (.of_forall fun g => ?_)
  change ‖spectralFourier ν (Multiplicative.ofAdd (g.toAdd.natAbs : ℤ))‖ =
    ‖spectralFourier ν g‖
  rcases Int.natAbs_eq g.toAdd with h | h
  · rw [show Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g from
      Multiplicative.toAdd.injective h.symm]
  · rw [show Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g⁻¹ from
      Multiplicative.toAdd.injective (show (g.toAdd.natAbs : ℤ) = -g.toAdd by omega),
      spectralFourier_inv, Complex.norm_conj]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Strong mixing in terms of the preimages of measurable sets.
Measure preservation is imposed separately. -/
def StrongMixingSets (T : X → X) (μ : Measure X) : Prop :=
  ∀ s t : Set X, MeasurableSet s → MeasurableSet t →
    Tendsto (fun n : ℕ => μ.real (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ.real s * μ.real t))

variable [IsProbabilityMeasure μ]

noncomputable def meanL2 (μ : Measure X) [IsProbabilityMeasure μ] : Lp ℂ 2 μ →L[ℂ] ℂ :=
  innerSL ℂ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ))

theorem meanL2_apply (f : Lp ℂ 2 μ) : meanL2 μ f = ∫ x, f x ∂μ := by
  change ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ), f⟫_ℂ = _
  rw [L2.inner_indicatorConstLp_one, setIntegral_univ]

theorem StrongMixingSets.indicators (h : StrongMixingSets T μ)
    (hT : MeasurePreserving T μ μ) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (a b : ℂ) :
    Tendsto (fun n : ℕ => ⟪indicatorConstLp 2 hs (measure_ne_top μ s) a,
      (pull hT ^ n) (indicatorConstLp 2 ht (measure_ne_top μ t) b)⟫_ℂ)
      atTop (𝓝 ⟪meanL2 μ (indicatorConstLp 2 hs (measure_ne_top μ s) a),
        meanL2 μ (indicatorConstLp 2 ht (measure_ne_top μ t) b)⟫_ℂ) := by
  rw [meanL2_apply, meanL2_apply, integral_indicatorConstLp, integral_indicatorConstLp,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul]
  refine ((h s t hs ht).smul_const ⟪a, b⟫_ℂ).congr' (.of_forall fun n => ?_)
  dsimp only
  rw [LinearIsometry.coe_pow]
  change _ = ⟪indicatorConstLp 2 hs (measure_ne_top μ s) a,
    (Lp.compMeasurePreserving T hT)^[n] (indicatorConstLp 2 ht (measure_ne_top μ t) b)⟫_ℂ
  rw [Lp.compMeasurePreserving_iterate, Lp.indicatorConstLp_compMeasurePreserving,
    L2.inner_indicatorConstLp_indicatorConstLp]

/-- The limit extends first in one argument, then in the other. The
uniform continuity moduli are independent of n because pullback is an isometry. -/
theorem StrongMixingSets.correlation (h : StrongMixingSets T μ)
    (hT : MeasurePreserving T μ μ) (g f : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ => ⟪g, (pull hT ^ n) f⟫_ℂ) atTop (𝓝 ⟪meanL2 μ g, meanL2 μ f⟫_ℂ) := by
  induction g using Lp.induction (p := 2) (hp_ne_top := ENNReal.ofNat_ne_top) with
  | @indicatorConst a s hs hμs =>
    let y := indicatorConstLp 2 hs hμs.ne a
    change Tendsto (fun n : ℕ => ⟪y, (pull hT ^ n) f⟫_ℂ) atTop (𝓝 ⟪meanL2 μ y, meanL2 μ f⟫_ℂ)
    induction f using Lp.induction (p := 2) (hp_ne_top := ENNReal.ofNat_ne_top) with
    | @indicatorConst b t ht hμt =>
      exact h.indicators hT hs ht a b
    | add hu hv _ hu' hv' =>
      simpa only [map_add, inner_add_right] using hu'.add hv'
    | isClosed =>
      have he : Equicontinuous (fun (n : ℕ) (x : Lp ℂ 2 μ) => ⟪y, (pull hT ^ n) x⟫_ℂ) := by
        refine Metric.equicontinuous_of_continuity_modulus (fun r => ‖y‖ * r) ?_ _ ?_
        · simpa only [mul_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ‖y‖
        · intro u v n
          rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, ← map_sub]
          simpa only [LinearIsometry.norm_map] using
            norm_inner_le_norm (𝕜 := ℂ) y ((pull hT ^ n) (u - v))
      exact he.isClosed_setOfPred_tendsto
        ((continuous_const (y := meanL2 μ y)).inner (𝕜 := ℂ) (meanL2 μ).continuous)
  | add hu hv _ hu' hv' =>
    simpa only [map_add, inner_add_left] using hu'.add hv'
  | isClosed =>
    have he : Equicontinuous (fun (n : ℕ) (y : Lp ℂ 2 μ) => ⟪y, (pull hT ^ n) f⟫_ℂ) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun r => r * ‖f‖) ?_ _ ?_
      · simpa only [zero_mul, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ‖f‖
      · intro u v n
        rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left]
        simpa only [LinearIsometry.norm_map] using
          norm_inner_le_norm (𝕜 := ℂ) (u - v) ((pull hT ^ n) f)
    exact he.isClosed_setOfPred_tendsto
      ((meanL2 μ).continuous.inner (𝕜 := ℂ) (continuous_const (y := meanL2 μ f)))

/-- Every mean-zero vector of a strongly mixing endomorphism is weakly stable. -/
theorem StrongMixingSets.decay (h : StrongMixingSets T μ) (hT : MeasurePreserving T μ μ)
    {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) (g : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ => ⟪g, (pull hT ^ n) f⟫_ℂ) atTop (𝓝 0) := by
  simpa only [meanL2_apply, hf, inner_zero_right] using h.correlation hT g f

/-- A positive measure representing the autocorrelations of a mean-zero
vector of a strongly mixing endomorphism is Rajchman. -/
theorem StrongMixingSets.rajchman (h : StrongMixingSets T μ) (hT : MeasurePreserving T μ μ)
    {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) (ν : Measure Frequency)
    (hν : ∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) =
      ⟪f, (pull hT ^ n) f⟫_ℂ) : Rajchman ν :=
  rajchman_of_positive_time ((h.decay hT hf f).congr' (.of_forall fun n => (hν n).symm))

section Dilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An isometry has a unitary extension on two copies of its Hilbert space.
Writing A for the adjoint of U and P for the projection 1 - UA, the
extension is (x,y) ↦ (Ux + Py, Ay). -/
theorem exists_unitary_extension (U : H →ₗᵢ[ℂ] H) :
    ∃ W : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H),
      ∀ x : H, W (WithLp.toLp 2 (x, 0)) = WithLp.toLp 2 (U x, 0) := by
  let A := U.toContinuousLinearMap.adjoint
  have hl (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, U y⟫_ℂ :=
    U.toContinuousLinearMap.adjoint_inner_left y x
  have hr (x y : H) : ⟪x, A y⟫_ℂ = ⟪U x, y⟫_ℂ :=
    U.toContinuousLinearMap.adjoint_inner_right x y
  have ha (x : H) : A (U x) = x := by
    apply ext_inner_right ℂ
    intro y
    rw [hl, U.inner_map_map]
  let V : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H) :=
    { toFun := fun w => WithLp.toLp 2 (U w.fst + (w.snd - U (A w.snd)), A w.snd)
      map_add' := by
        intro w z
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [map_add]
        abel
      map_smul' := by
        intro c w
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [smul_add, smul_sub] }
  have hv (w z : WithLp 2 (H × H)) : ⟪V w, V z⟫_ℂ = ⟪w, z⟫_ℂ := by
    change ⟪U w.fst + (w.snd - U (A w.snd)), U z.fst + (z.snd - U (A z.snd))⟫_ℂ +
      ⟪A w.snd, A z.snd⟫_ℂ = ⟪w.fst, z.fst⟫_ℂ + ⟪w.snd, z.snd⟫_ℂ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      U.inner_map_map]
    rw [← hr w.fst z.snd, ← hl w.snd z.fst, ← hr (A w.snd) z.snd, ← hl w.snd (A z.snd)]
    abel
  have hs : Function.Surjective V := by
    intro w
    refine ⟨WithLp.toLp 2 (A w.fst, (w.fst - U (A w.fst)) + U w.snd), ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [V, ha]
  refine ⟨LinearIsometryEquiv.ofSurjective (V.isometryOfInner hv) hs, ?_⟩
  intro x
  change V (WithLp.toLp 2 (x, 0)) = _
  simp [V]

/-- Even without a measurable inverse, a finite positive spectral measure
exists and is determined uniquely by the nonnegative time coefficients. -/
theorem existsUnique_spectralMeasure (U : H →ₗᵢ[ℂ] H) (f : H) :
    ∃! ν : Measure Frequency, IsFiniteMeasure ν ∧
      ∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) = ⟪f, (U ^ n) f⟫_ℂ := by
  obtain ⟨W, hW⟩ := exists_unitary_extension U
  let j (x : H) := WithLp.toLp 2 (x, (0 : H))
  have hi : ∀ n : ℕ, (W.toLinearIsometry ^ n) (j f) = j ((U ^ n) f) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', LinearIsometry.coe_mul, Function.comp_apply, ih]
      exact hW _
  let ν := dualVectorSpectralMeasure (action W) (j f)
  have hν (n : ℕ) : spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) = ⟪f, (U ^ n) f⟫_ℂ := by
    unfold ν
    rw [spectralFourier_dualVectorSpectralMeasure, action_nat, hi]
    simp [j]
  refine ⟨ν, ⟨inferInstance, hν⟩, ?_⟩
  rintro ρ ⟨hρ, he⟩
  let _ : IsFiniteMeasure ρ := hρ
  apply eq_of_spectralFourier_eq
  intro g
  have hn := (he g.toAdd.natAbs).trans (hν g.toAdd.natAbs).symm
  rcases Int.natAbs_eq g.toAdd with h | h
  · rw [show Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g from
      Multiplicative.toAdd.injective h.symm] at hn
    exact hn
  · rw [show Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g⁻¹ from
      Multiplicative.toAdd.injective (show (g.toAdd.natAbs : ℤ) = -g.toAdd by omega),
      spectralFourier_inv, spectralFourier_inv] at hn
    exact (starRingEnd ℂ).injective hn

/-- Absence of decaying coefficients forces an isometry to be onto:
every vector in the orthogonal complement of its range is wandering. -/
theorem NoDecay.surjective {U : H →ₗᵢ[ℂ] H} (h : NoDecay U) :
    Function.Surjective U := by
  intro x
  let A := U.toContinuousLinearMap.adjoint
  have hl (x y : H) : ⟪A x, y⟫_ℂ = ⟪x, U y⟫_ℂ :=
    U.toContinuousLinearMap.adjoint_inner_left y x
  refine ⟨A x, ?_⟩
  have hz : x - U (A x) = 0 := by
    apply h
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_const_nhds.congr'
    refine .of_forall fun n => ?_
    dsimp only
    rw [pow_succ', LinearIsometry.coe_mul, Function.comp_apply, inner_sub_left,
      U.inner_map_map, hl, sub_self]
  exact (sub_eq_zero.mp hz).symm

/-- The no-decay hypothesis alone suffices for singularity of each
vector measure with respect to every finite Rajchman measure. -/
theorem NoDecay.singular {U : H →ₗᵢ[ℂ] H} (h : NoDecay U) (f : H)
    {ν ρ : Measure Frequency} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) = ⟪f, (U ^ n) f⟫_ℂ)
    (hρ : Rajchman ρ) : ν ⟂ₘ ρ := by
  let W := LinearIsometryEquiv.ofSurjective U h.surjective
  have hw : W.toLinearIsometry = U := by ext; rfl
  let σ := dualVectorSpectralMeasure (action W) f
  have hσ (n : ℕ) : spectralFourier σ (Multiplicative.ofAdd (n : ℤ)) = ⟪f, (U ^ n) f⟫_ℂ := by
    unfold σ
    rw [spectralFourier_dualVectorSpectralMeasure, action_nat, hw]
  have he : ν = σ := (existsUnique_spectralMeasure U f).unique
    ⟨inferInstance, hν⟩ ⟨inferInstance, hσ⟩
  rw [he]
  exact vector_singular W (by rwa [hw]) f hρ

end Dilation

/-- The Rajchman conclusion with existence and uniqueness of the
positive-time spectral measure included. -/
theorem StrongMixingSets.existsUnique_rajchman (h : StrongMixingSets T μ)
    (hT : MeasurePreserving T μ μ) {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) :
    ∃! ν : Measure Frequency, IsFiniteMeasure ν ∧ Rajchman ν ∧
      ∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) =
        ⟪f, (pull hT ^ n) f⟫_ℂ := by
  obtain ⟨ν, ⟨hfin, he⟩, hu⟩ := existsUnique_spectralMeasure (pull hT) f
  exact ⟨ν, ⟨hfin, h.rajchman hT hf ν he, he⟩, fun ρ hρ => hu ρ ⟨hρ.1, hρ.2.2⟩⟩

/-- Spectral disjointness tested on vectors, including strongly mixing
probability-preserving maps not assumed invertible. -/
theorem StrongMixingSets.disjoint (h : StrongMixingSets T μ)
    (hT : MeasurePreserving T μ μ) {g : Lp ℂ 2 μ} (hg : ∫ x, g x ∂μ = 0)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →ₗᵢ[ℂ] H} (hU : NoDecay U) (f : H)
    {ν ρ : Measure Frequency} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) = ⟪f, (U ^ n) f⟫_ℂ)
    (hρ : ∀ n : ℕ, spectralFourier ρ (Multiplicative.ofAdd (n : ℤ)) =
      ⟪g, (pull hT ^ n) g⟫_ℂ) : ν ⟂ₘ ρ :=
  hU.singular f hν (h.rajchman hT hg ρ hρ)

end IET
