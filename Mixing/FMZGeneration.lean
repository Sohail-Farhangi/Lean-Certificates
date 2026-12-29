module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## Mixing.EventMixing -/

section

noncomputable section

namespace Mixing

open Filter MeasureTheory Set
open scoped Topology

universe u

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- The L² equivalence class of the indicator of a measurable event. -/
def eventVector (S : System G X) {A : Set X} (hA : MeasurableSet A) :
    Lp ℂ 2 S.measure := indicatorConstLp 2 hA (measure_ne_top _ _) 1

/-- The mean of the indicator of an event is its probability. -/
theorem integral_eventVector (S : System G X) {A : Set X} (hA : MeasurableSet A) :
    ∫ x, eventVector S hA x ∂S.measure = (S.measure.real A : ℂ) := by
  exact (integral_congr_ae indicatorConstLp_coeFn).trans (by rw [integral_indicator hA]; simp)

theorem koopman_event_coeff (S : System G X) (g : G) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℂ (eventVector S hA) (S.koopmanRep g (eventVector S hB)) =
      (S.measure.real (A ∩ S.act g ⁻¹' B) : ℂ) := by
  change inner ℂ (eventVector S hA)
    (Lp.compMeasurePreserving (S.act g) (S.preserves g) (eventVector S hB)) = _
  rw [eventVector, eventVector, Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _

/-- The event formulation in part (iii) of Theorem 1.3. `Measure.real` represents
the values of the probability measure as real numbers. -/
def System.IsUMixingEvents (S : System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ p ∈ P, ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (S.measure.real A * S.measure.real B))

/-- A bounded operator vanishes if all its matrix coefficients on event indicators vanish. -/
theorem zero_of_event_coefficients (S : System G X) (D : Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure)
    (hD : ∀ A B : Set X, ∀ (hA : MeasurableSet A) (hB : MeasurableSet B),
      inner ℂ (eventVector S hA) (D (eventVector S hB)) = 0) : D = 0 := by
  have hind : ∀ (z : ℂ) (A : Set X) (hA : MeasurableSet A),
      (Lp.simpleFunc.indicatorConst (μ := S.measure) 2 hA (measure_ne_top _ _) z : Lp ℂ 2 S.measure) =
        z • eventVector S hA := by
    intro z A hA
    let e := Lp.simpleFunc.indicatorConst (μ := S.measure) 2 hA (measure_ne_top _ _) z
    have he := (Lp.simpleFunc.toSimpleFunc_eq_toFun e).symm.trans
      (Lp.simpleFunc.toSimpleFunc_indicatorConst hA (measure_ne_top _ _) z)
    apply Lp.ext
    filter_upwards [he, Lp.coeFn_smul z (eventVector S hA),
      indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top S.measure A) (c := (1 : ℂ))]
      with x hx hc heA
    rw [hx, hc]
    change _ = z * eventVector S hA x
    rw [show eventVector S hA x = _ from heA]
    classical
    by_cases h : x ∈ A <;> simp [h]
  have hleft : ∀ (f : Lp ℂ 2 S.measure) (B : Set X) (hB : MeasurableSet B),
      inner ℂ f (D (eventVector S hB)) = 0 := by
    intro f B hB
    refine Lp.induction (μ := S.measure) (p := 2) (by norm_num)
      (fun f ↦ inner ℂ f (D (eventVector S hB)) = 0) ?_ ?_ ?_ f
    · intro c A hA hmass
      rw [hind c A hA, inner_smul_left, hD A B hA hB, mul_zero]
    · intro x y hx₀ hy₀ _ hx hy
      change inner ℂ ((hx₀.add hy₀).toLp (x + y)) (D (eventVector S hB)) = 0
      rw [MemLp.toLp_add hx₀ hy₀, inner_add_left, hx, hy, add_zero]
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_left ℂ
  intro f
  rw [zero_apply, inner_zero_right]
  refine Lp.induction (μ := S.measure) (p := 2) (by norm_num)
    (fun k ↦ inner ℂ f (D k) = 0) ?_ ?_ ?_ k
  · intro c B hB hmass
    rw [hind c B hB, map_smul, inner_smul_right, hleft f B hB, mul_zero]
  · intro x y hx₀ hy₀ _ hx hy
    change inner ℂ f (D ((hx₀.add hy₀).toLp (x + y))) = 0
    rw [MemLp.toLp_add hx₀ hy₀, map_add, inner_add_right, hx, hy, add_zero]
  · exact isClosed_eq (continuous_const.inner D.continuous) continuous_const

/-- Equivalence of the event and Koopman formulations of Theorem 1.3(iii). -/
theorem System.isUMixing_iff_events (S : System G X) (P : Set (Ultrafilter G)) :
    S.IsUMixing P ↔ S.IsUMixingEvents P := by
  rw [S.isUMixing_iff_lp_correlations]
  constructor
  · intro h p hp A B hA hB
    have hlim := h p hp (eventVector S hA) (eventVector S hB)
    simp only [koopman_event_coeff, integral_eventVector, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul] at hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hlim
  · intro h p hp f k
    let c := constantOne S.measure
    let Q := InnerProductSpace.rankOne ℂ c c
    let A := ultrafilterOperator S.koopmanRep p
    have hQ (f k : Lp ℂ 2 S.measure) :
        inner ℂ f (Q k) = star (∫ x, f x ∂S.measure) * ∫ x, k x ∂S.measure := by
      simp only [Q, InnerProductSpace.rankOne_apply, inner_smul_right]
      rw [mul_comm, ← inner_conj_symm]
      exact congrArg₂ (· * ·) (congrArg star (inner_constantOne_left _ f))
        (inner_constantOne_left _ k)
    have hzero : A - Q = 0 := by
      apply zero_of_event_coefficients S
      intro C D hC hD
      have hc := (Complex.continuous_ofReal.tendsto _).comp (h p hp C D hC hD)
      have hl := tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hC) (eventVector S hD)
      simp only [koopman_event_coeff] at hl
      have he := tendsto_nhds_unique hl hc
      rw [sub_apply, inner_sub_right, hQ, integral_eventVector,
        integral_eventVector, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact sub_eq_zero.mpr he
    have hAQ : A = Q := sub_eq_zero.mp hzero
    have hl := tendsto_ultrafilterOperator_coeff S.koopmanRep p f k
    change Tendsto _ _ (𝓝 (inner ℂ f (A k))) at hl
    rwa [hAQ, hQ] at hl

/-- Theorem 1.3 with part (iii) stated directly in terms of measurable events. -/
theorem theorem1_3_events {G : Type*} {X : Type u} [CommGroup G] [MeasurableSpace X]
    (S : System G X) (P : Set (Ultrafilter G)) :
    (S.IsUMixingEvents P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUGenerated V P →
        SpectrallyDisjoint S.koopmanZeroRep V) ∧
    (S.IsUMixingEvents P ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y), T.IsUGenerated P → Disjoint S T) :=
  ⟨(S.isUMixing_iff_events P).symm.trans (theorem1_3 S P).1,
    (S.isUMixing_iff_events P).symm.trans (theorem1_3 S P).2⟩

end Mixing
end
end

/-! ## Mixing.FibreMass -/

section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The fibre-mass argument in Theorem 5.2.

The input from the partially rigid Markov operator is `hmajorize`: each
indicator admits a factor-measurable image with the same integral and with
pointwise lower bound `a` on that event. -/
theorem ae_measure_gap_of_fibre_majorization
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : Kernel Y X) [IsMarkovKernel κ] (π : X → Y) (hπ : Measurable π)
    (hfibre : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    (a : ℝ≥0∞)
    (hmajorize : ∀ A : Set X, MeasurableSet A →
      ∃ h : Y → ℝ≥0∞, Measurable h ∧
        (∀ᵐ x ∂(κ ∘ₘ ν), x ∈ A → a ≤ h (π x)) ∧
        (∫⁻ y, h y ∂ν) = (κ ∘ₘ ν) A)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ y ∂ν, κ y A = 0 ∨ a ≤ κ y A := by
  classical
  let E : Set Y := {y | 0 < κ y A ∧ κ y A < a}
  have hm := κ.measurable_coe hA
  have hE : MeasurableSet E := (measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const)
  have hνE : ν E = 0 := by
    by_contra hpos
    let A' := A ∩ π ⁻¹' E
    have hA' : MeasurableSet A' := hA.inter (hπ hE)
    obtain ⟨h, _, hlo, hμ⟩ := hmajorize A' hA'
    have hcomp : (κ ∘ₘ ν) A' = ∫⁻ y in E, κ y A ∂ν := by
      rw [Measure.bind_apply hA' κ.aemeasurable, ← lintegral_indicator hE]
      apply lintegral_congr_ae
      filter_upwards [hfibre] with y hy
      by_cases hyE : y ∈ E
      · rw [indicator_of_mem hyE]
        apply measure_congr
        filter_upwards [hy] with x hx
        exact propext ⟨fun he ↦ he.1, fun he ↦ ⟨he, by simpa only [mem_preimage, hx] using hyE⟩⟩
      · rw [indicator_of_notMem hyE]
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hy] with x hx hxA
        exact hyE (by simpa only [mem_preimage, hx] using hxA.2)
    have haE : ∀ᵐ y ∂ν, y ∈ E → a ≤ h y := by
      filter_upwards [hfibre, Measure.ae_ae_of_ae_comp hlo] with y hy hAy hyE
      have hmem : ¬ ∀ᵐ x ∂κ y, x ∉ A := by
        rw [← measure_eq_zero_iff_ae_notMem]
        exact (show 0 < κ y A from hyE.1).ne'
      have hex : ∃ x, x ∈ A ∧ π x = y ∧ (x ∈ A' → a ≤ h (π x)) := by
        by_contra! hn
        apply hmem
        filter_upwards [hy, hAy] with x hx hx' hxA
        obtain ⟨hxA', hlt⟩ := hn x hxA hx
        exact (not_lt_of_ge (hx' hxA')) hlt
      obtain ⟨x, hxA, hxy, hAx⟩ := hex
      specialize hAx ⟨hxA, by simpa only [mem_preimage, hxy] using hyE⟩
      simpa only [hxy] using hAx
    have hbound : a * ν E ≤ ∫⁻ y, h y ∂ν := by
      rw [← lintegral_indicator_const hE]
      apply lintegral_mono_ae
      filter_upwards [haE] with y hy
      by_cases hyE : y ∈ E
      · simpa only [indicator_of_mem hyE] using hy hyE
      · simp only [indicator_of_notMem hyE, zero_le]
    have hstrict : (∫⁻ y in E, κ y A ∂ν) < a * ν E := by
      rw [← setLIntegral_const E a]
      apply lintegral_strict_mono
      · intro hz
        exact hpos (by simpa using congrArg (fun μ : Measure Y ↦ μ univ) hz)
      · exact measurable_const.aemeasurable
      · rw [← hcomp]
        exact measure_ne_top _ _
      · rw [ae_restrict_iff' hE]
        exact ae_of_all _ fun y hy ↦ hy.2
    rw [hμ, hcomp] at hbound
    exact (not_lt_of_ge hbound) hstrict
  rw [ae_iff]
  have hcompl : {y | ¬ (κ y A = 0 ∨ a ≤ κ y A)} = E := by
    ext y
    simp only [E, mem_ofPred_eq, not_or, not_le, pos_iff_ne_zero]
  rw [hcompl]
  exact hνE

private theorem ae_ball_mass_of_fibre_majorization
    [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : Kernel Y X) [IsMarkovKernel κ] (π : X → Y) (hπ : Measurable π)
    (hfibre : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    (a : ℝ≥0∞)
    (hmajorize : ∀ A : Set X, MeasurableSet A →
      ∃ h : Y → ℝ≥0∞, Measurable h ∧
        (∀ᵐ x ∂(κ ∘ₘ ν), x ∈ A → a ≤ h (π x)) ∧
        (∫⁻ y, h y ∂ν) = (κ ∘ₘ ν) A) :
    ∀ᵐ y ∂ν, ∀ x ∈ (κ y).support, ∀ r : ℝ, 0 < r → a ≤ κ y (Metric.ball x r) := by
  let basis := TopologicalSpace.countableBasis X
  have hgap (A : basis) : ∀ᵐ y ∂ν, κ y A = 0 ∨ a ≤ κ y A :=
    ae_measure_gap_of_fibre_majorization ν κ π hπ hfibre a hmajorize
      (TopologicalSpace.isOpen_of_mem_countableBasis A.property).measurableSet
  filter_upwards [ae_all_iff.2 hgap] with y hy
  intro x hx r hr
  have hnhds := Metric.ball_mem_nhds x hr
  obtain ⟨A, hA, hxA, hsub⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hnhds
  have hpos := (Measure.mem_support_iff_forall x).mp hx A
    ((TopologicalSpace.isOpen_of_mem_countableBasis hA).mem_nhds hxA)
  exact ((hy ⟨A, hA⟩).resolve_left hpos.ne').trans (measure_mono hsub)

/-- The finite-support conclusion of the fibre-mass argument, with a simultaneous
almost-everywhere assertion over a countable open basis. -/
theorem ae_finite_fibre_support_of_majorization
    [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : Kernel Y X) [IsMarkovKernel κ] (π : X → Y) (hπ : Measurable π)
    (hfibre : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    (a : ℝ≥0∞) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hmajorize : ∀ A : Set X, MeasurableSet A →
      ∃ h : Y → ℝ≥0∞, Measurable h ∧
        (∀ᵐ x ∂(κ ∘ₘ ν), x ∈ A → a ≤ h (π x)) ∧
        (∫⁻ y, h y ∂ν) = (κ ∘ₘ ν) A) :
    ∀ᵐ y ∂ν, ∃ s : Finset X, (s : Set X) = (κ y).support ∧ (κ y) (s : Set X)ᶜ = 0 ∧
      (s.card : ℝ≥0∞) * a ≤ 1 := by
  filter_upwards [ae_ball_mass_of_fibre_majorization ν κ π hπ hfibre a hmajorize] with y hy
  exact finite_support_of_support_ball_lower_bound _ ha ha₁ hy

/-- Fibre majorization bounds the mass of the conditional atom at almost every original point. -/
theorem ae_atom_mass_of_fibre_majorization
    [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MeasurableEq Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : Kernel Y X) [IsMarkovKernel κ] (π : X → Y) (hπ : Measurable π)
    (hfibre : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    (a : ℝ≥0∞)
    (hmajorize : ∀ A : Set X, MeasurableSet A →
      ∃ h : Y → ℝ≥0∞, Measurable h ∧
        (∀ᵐ x ∂(κ ∘ₘ ν), x ∈ A → a ≤ h (π x)) ∧
        (∫⁻ y, h y ∂ν) = (κ ∘ₘ ν) A) :
    ∀ᵐ x ∂(κ ∘ₘ ν), a ≤ κ (π x) {x} := by
  have hm : Measurable (fun x : X => κ (π x) {x}) := by
    have he : MeasurableSet {w : X × X | w.2 = w.1} :=
      measurableSet_eq_fun measurable_snd measurable_fst
    have hh : Measurable (fun x : X => (Kernel.id ×ₖ κ.comap π hπ) x {w : X × X | w.2 = w.1}) :=
      (Kernel.id ×ₖ κ.comap π hπ).measurable_coe he
    convert hh using 1
    funext x
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left he]
    congr 1
  apply Measure.ae_comp_of_ae_ae (measurableSet_le measurable_const hm)
  filter_upwards [hfibre, ae_ball_mass_of_fibre_majorization ν κ π hπ hfibre a hmajorize]
    with y hfy hy
  filter_upwards [hfy, (κ y).support_mem_ae] with x hxy hx
  rw [hxy]
  exact measure_singleton_ge_of_ball_lower_bound _ (hy x hx)

end Mixing
end

/-! ## Mixing.RigidEventBounds -/

section

namespace Mixing

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- The partial rigidity hypothesis of Definition 2, expressed using the
automatic weak limits of the diagonal event correlations. -/
def System.IsPartiallyRigidAlong (S : System G X) (p : Ultrafilter G) (a : ℝ) : Prop :=
  ∀ (A : Set X) (hA : MeasurableSet A), a * S.measure.real A ≤
    (inner ℂ (eventVector S hA) (ultrafilterOperator S.koopmanRep p (eventVector S hA))).re

/-- The domination of event images used in Theorem 5.2. Diagonal correlations
give this stronger pointwise inequality by testing on all measurable sets. -/
theorem System.ae_event_dominated_of_partialRigidity (S : System G X)
    (p : Ultrafilter G) (a : ℝ) (h : S.IsPartiallyRigidAlong p a)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂S.measure, A.indicator (fun _ ↦ a) x ≤
      ((ultrafilterOperator S.koopmanRep p (eventVector S hA)) x).re := by
  let v := ultrafilterOperator S.koopmanRep p (eventVector S hA)
  have hIntegrable : Integrable (fun x ↦ v x) S.measure :=
    (Lp.memLp v).integrable (by norm_num)
  apply ae_le_of_forall_setIntegral_le (integrable_const a |>.indicator hA) hIntegrable.re
  intro D hD _
  let C := A ∩ D
  have hC : MeasurableSet C := hA.inter hD
  have hCD : ∀ g, S.measure.real (C ∩ S.act g ⁻¹' C) ≤ S.measure.real (D ∩ S.act g ⁻¹' A) := by
    intro g
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    exact ⟨hx.1.2, hx.2.1⟩
  have h₁ := (Complex.continuous_re.tendsto _).comp
    (tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hC) (eventVector S hC))
  have h₂ := (Complex.continuous_re.tendsto _).comp
    (tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hD) (eventVector S hA))
  simp only [Function.comp_def, koopman_event_coeff, Complex.ofReal_re] at h₁ h₂
  have hle := (h C hC).trans (le_of_tendsto_of_tendsto' h₁ h₂ hCD)
  change a * S.measure.real C ≤ (inner ℂ (eventVector S hD) v).re at hle
  rw [eventVector, L2.inner_indicatorConstLp_one] at hle
  change _ ≤ RCLike.re (∫ x in D, v x ∂S.measure) at hle
  rw [← integral_re (hIntegrable.integrableOn)] at hle
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, inter_comm D A, mul_comm]
  exact hle

private theorem System.ultrafilterOperator_integral (S : System G X) (p : Ultrafilter G)
    (v : Lp ℂ 2 S.measure) :
    (∫ x, (ultrafilterOperator S.koopmanRep p v) x ∂S.measure) = ∫ x, v x ∂S.measure := by
  simp only [← inner_constantOne_left]
  have hlim := tendsto_ultrafilterOperator_coeff S.koopmanRep p (constantOne S.measure) v
  have heq : (fun g ↦ inner ℂ (constantOne S.measure) (S.koopmanRep g v)) =
      fun _ ↦ inner ℂ (constantOne S.measure) v := by
    funext g
    change inner ℂ (constantOne S.measure) (S.koopman g v) = _
    conv_lhs => rw [← S.koopman_constantOne g]
    exact (S.koopman g).inner_map_map _ _
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem event_limit_fibre_majorization {Y : Type*} [MeasurableSpace Y]
    {S : System G X} {T : System G Y} (π : FactorMap S T)
    (κ : Kernel Y X) [IsMarkovKernel κ] (hκ : κ ∘ₘ T.measure = S.measure)
    (p : Ultrafilter G) {a : ℝ} (ha : 0 < a)
    (hRigid : S.IsPartiallyRigidAlong p a)
    (hFactor : Set.range (ultrafilterOperator S.koopmanRep p) ⊆ Set.range π.pullback) :
    ∀ A : Set X, MeasurableSet A →
      ∃ h : Y → ℝ≥0∞, Measurable h ∧
        (∀ᵐ x ∂(κ ∘ₘ T.measure), x ∈ A → ENNReal.ofReal a ≤ h (π.toFun x)) ∧
        (∫⁻ y, h y ∂T.measure) = (κ ∘ₘ T.measure) A := by
  intro A hA
  let v := ultrafilterOperator S.koopmanRep p (eventVector S hA)
  obtain ⟨w, hw⟩ := hFactor ⟨eventVector S hA, rfl⟩
  let H : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y).re
  have hH : Measurable H := (Complex.continuous_re.measurable.comp
    (Lp.stronglyMeasurable w).measurable).ennreal_ofReal
  have hW := Lp.coeFn_compMeasurePreserving w π.preserves
  change π.pullback w =ᵐ[S.measure] w ∘ π.toFun at hW
  rw [hw] at hW
  have hLower := S.ae_event_dominated_of_partialRigidity p a hRigid hA
  refine ⟨H, hH, ?_, ?_⟩
  · rw [hκ]
    filter_upwards [hLower, hW] with x hx hWx hxA
    rw [indicator_of_mem hxA, hWx] at hx
    exact ENNReal.ofReal_le_ofReal hx
  · rw [hκ, ← π.preserves.lintegral_comp hH]
    change (∫⁻ x, (H ∘ π.toFun) x ∂S.measure) = _
    have hEq : (H ∘ π.toFun) =ᵐ[S.measure] fun x ↦ ENNReal.ofReal (v x).re :=
      hW.symm.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ENNReal.ofReal z.re) hx
    rw [lintegral_congr_ae hEq]
    have hInt : Integrable (fun x ↦ v x) S.measure := (Lp.memLp v).integrable (by norm_num)
    have hNonneg : ∀ᵐ x ∂S.measure, 0 ≤ (v x).re := by
      filter_upwards [hLower] with x hx
      exact (indicator_nonneg (fun _ _ ↦ ha.le) x).trans hx
    change (∫⁻ x, ENNReal.ofReal (RCLike.re (v x)) ∂S.measure) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt.re hNonneg, integral_re hInt,
      S.ultrafilterOperator_integral p, integral_eventVector]
    change ENNReal.ofReal (S.measure A).toReal = S.measure A
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Finite fibres in the first assertion of Theorem 5.2, given a factor
realization admitting the indicated disintegration and containing all weak-limit images. -/
theorem ae_finite_fibre_support_of_partialRigidity {Y : Type*} [MeasurableSpace Y]
    [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    {S : System G X} {T : System G Y} (π : FactorMap S T)
    (κ : Kernel Y X) [IsMarkovKernel κ] (hκ : κ ∘ₘ T.measure = S.measure)
    (hfibre : ∀ᵐ y ∂T.measure, ∀ᵐ x ∂κ y, π.toFun x = y)
    (p : Ultrafilter G) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hRigid : S.IsPartiallyRigidAlong p a)
    (hFactor : Set.range (ultrafilterOperator S.koopmanRep p) ⊆ Set.range π.pullback) :
    ∀ᵐ y ∂T.measure, ∃ s : Finset X, (s : Set X) = (κ y).support ∧ (κ y) (s : Set X)ᶜ = 0 ∧
      (s.card : ℝ≥0∞) * ENNReal.ofReal a ≤ 1 :=
  ae_finite_fibre_support_of_majorization T.measure κ π.toFun π.preserves.measurable hfibre
    (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha) (by simpa using ENNReal.ofReal_le_ofReal ha₁)
    (event_limit_fibre_majorization π κ hκ p ha hRigid hFactor)

/-- The conditional atom at almost every point of a partially rigid system has
mass at least the rigidity parameter over the generated factor. -/
theorem ae_atom_mass_of_partialRigidity {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    {S : System G X} {T : System G Y} (π : FactorMap S T)
    (κ : Kernel Y X) [IsMarkovKernel κ] (hκ : κ ∘ₘ T.measure = S.measure)
    (hfibre : ∀ᵐ y ∂T.measure, ∀ᵐ x ∂κ y, π.toFun x = y)
    (p : Ultrafilter G) {a : ℝ} (ha : 0 < a)
    (hRigid : S.IsPartiallyRigidAlong p a)
    (hFactor : Set.range (ultrafilterOperator S.koopmanRep p) ⊆ Set.range π.pullback) :
    ∀ᵐ x ∂S.measure, ENNReal.ofReal a ≤ κ (π.toFun x) {x} := by
  rw [← hκ]
  exact ae_atom_mass_of_fibre_majorization T.measure κ π.toFun π.preserves.measurable hfibre
    (ENNReal.ofReal a) (event_limit_fibre_majorization π κ hκ p ha hRigid hFactor)

end Mixing
end

/-! ## Mixing.StandardGeneratedFactor -/

section

noncomputable section

namespace Mixing

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ProbabilityTheory

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- The orbit observations associated with a sequence of L² functions. -/
def System.observe (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    X → (G × ℕ → ℂ) :=
  fun x i ↦ v i.2 (S.act i.1 x)

theorem System.observe_measurable (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    Measurable (S.observe v) := by
  apply Measurable.of_eval
  intro i
  exact (Lp.stronglyMeasurable (v i.2)).measurable.comp (S.preserves i.1).measurable

/-- Translation of the group coordinate of an orbit observation. -/
def shiftObservation (g : G) (y : G × ℕ → ℂ) : G × ℕ → ℂ :=
  fun i ↦ y (i.1 * g, i.2)

theorem System.observe_equivariant (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) (g : G) :
    S.observe v ∘ S.act g = shiftObservation g ∘ S.observe v := by
  funext x i
  change v i.2 (S.act i.1 (S.act g x)) = v i.2 (S.act (i.1 * g) x)
  rw [S.act_mul]
  rfl

/-- The shift system of the observed names of a sequence of L² functions.
Its underlying space is standard Borel because the coordinate set is countable. -/
def System.observationSystem (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    System G (G × ℕ → ℂ) where
  measure := S.measure.map (S.observe v)
  probability := (Measure.isProbabilityMeasure_map_iff (S.observe_measurable v).aemeasurable).2
    S.probability
  act := shiftObservation
  act_one := by funext y i; simp [shiftObservation]
  act_mul g h := by funext y i; simp [shiftObservation, mul_assoc]
  preserves g := by
    have hm : Measurable (shiftObservation (G := G) g) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i.1 * g, i.2)
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm (S.observe_measurable v), ← S.observe_equivariant v g,
      ← Measure.map_map (S.observe_measurable v) (S.preserves g).measurable,
      (S.preserves g).map_eq]

def System.observationFactor (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    FactorMap S (S.observationSystem v) :=
  ⟨S.observe v, ⟨S.observe_measurable v, rfl⟩, S.observe_equivariant v⟩

theorem System.observation_mem_range (S : System G X) (v : ℕ → Lp ℂ 2 S.measure)
    (n : ℕ) : v n ∈ Set.range (S.observationFactor v).pullback := by
  let F := S.observationFactor v
  let f : (G × ℕ → ℂ) → ℂ := fun y ↦ y (1, n)
  have hf : Measurable f := measurable_pi_apply (1, n)
  have hcomp : f ∘ F.toFun = (v n : X → ℂ) := by
    funext x
    change v n (S.act 1 x) = v n x
    rw [S.act_one]
    rfl
  have hm : MemLp f 2 (S.observationSystem v).measure := by
    have hh : MemLp (f ∘ F.toFun) 2 S.measure := hcomp.symm ▸ Lp.memLp (v n)
    change MemLp f 2 (S.measure.map F.toFun)
    exact (memLp_map_measure_iff hf.aestronglyMeasurable F.preserves.aemeasurable).2 hh
  refine ⟨hm.toLp f, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hm.toLp f) F.preserves).trans
    ((F.preserves.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans
      (EventuallyEq.of_eq hcomp))

variable (S : System G X) [SeparableSpace (Lp ℂ 2 S.measure)]

/-- A standard Borel realization of the generated factor for a singleton family,
using the names of the images of a dense sequence under the Koopman ultrafilter limit. -/
def System.standardGeneratedFactor (p : Ultrafilter G) : System G (G × ℕ → ℂ) :=
  S.observationSystem fun n ↦ ultrafilterOperator S.koopmanRep p (denseSeq _ n)

def System.standardGeneratedFactorMap (p : Ultrafilter G) :
    FactorMap S (S.standardGeneratedFactor p) :=
  S.observationFactor fun n ↦ ultrafilterOperator S.koopmanRep p (denseSeq _ n)

theorem System.range_ultrafilterOperator_le_standardFactor (p : Ultrafilter G) :
    Set.range (ultrafilterOperator S.koopmanRep p) ⊆
      Set.range (S.standardGeneratedFactorMap p).pullback := by
  let A := ultrafilterOperator S.koopmanRep p
  let F := S.standardGeneratedFactorMap p
  have hClosed : IsClosed (A ⁻¹' Set.range F.pullback) :=
    F.pullback.isometry.isClosedEmbedding.isClosed_range.preimage A.continuous
  have hDense : Set.range (denseSeq (Lp ℂ 2 S.measure)) ⊆ A ⁻¹' Set.range F.pullback := by
    rintro _ ⟨n, rfl⟩
    exact S.observation_mem_range (fun i ↦ A (denseSeq _ i)) n
  have h := closure_minimal hDense hClosed
  rw [(denseRange_denseSeq _).closure_range] at h
  rintro _ ⟨f, rfl⟩
  exact h (mem_univ f)

/-- The defining observations of the standard realization are measurable for
the generated σ-algebra. -/
theorem System.standardGeneratedFactorMap_generatedSigma (p : Ultrafilter G) :
    @Measurable X (G × ℕ → ℂ) (S.generatedSigma {p}) _ (S.standardGeneratedFactorMap p).toFun := by
  apply @Measurable.of_eval _ _ _ (S.generatedSigma {p})
  intro i
  exact ((S.generatedSigma_measurable_image {p} (mem_singleton p) (denseSeq _ i.2)).comp
    (S.generatedSigma_act_measurable {p} i.1))

/-- The pullback σ-algebra with the ambient measurable null sets adjoined. -/
@[instance_reducible]
def completedPullbackSigma {Y : Type*} [MeasurableSpace Y] (μ : Measure X) (f : X → Y) :
    MeasurableSpace X :=
  MeasurableSpace.generateFrom {A | (MeasurableSet A ∧ μ A = 0) ∨
    ∃ B : Set Y, MeasurableSet B ∧ A = f ⁻¹' B}

/-- The standard Borel realization in Theorem 5.2 has exactly the generated
σ-algebra when its pullbacks are considered modulo ambient null sets. -/
theorem System.standardGeneratedFactorMap_completedPullbackSigma (p : Ultrafilter G) :
    completedPullbackSigma S.measure (S.standardGeneratedFactorMap p).toFun = S.generatedSigma {p} := by
  let F := S.standardGeneratedFactorMap p
  have hNull {A : Set X} (hA : MeasurableSet A) (h0 : S.measure A = 0) :
      @MeasurableSet X (completedPullbackSigma S.measure F.toFun) A :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hA, h0⟩)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A (⟨hA, h0⟩ | ⟨B, hB, rfl⟩)
    · exact S.generatedSigma_measurableSet_null {p} hA h0
    · exact S.standardGeneratedFactorMap_generatedSigma p hB
  · apply MeasurableSpace.generateFrom_le
    rintro _ (⟨hA, h0⟩ | ⟨q, hq, f, B, hB, rfl⟩)
    · exact hNull hA h0
    · have heq : q = p := mem_singleton_iff.mp hq
      subst q
      let v := ultrafilterOperator S.koopmanRep p f
      obtain ⟨w, hw⟩ := S.range_ultrafilterOperator_le_standardFactor p ⟨f, rfl⟩
      have hAe : (v : X → ℂ) =ᵐ[S.measure] w ∘ F.toFun := by
        change F.pullback w = v at hw
        rw [← hw]
        exact Lp.coeFn_compMeasurePreserving w F.preserves
      let A := v ⁻¹' B
      let D := (w ∘ F.toFun) ⁻¹' B
      have hA : MeasurableSet A := (Lp.stronglyMeasurable v).measurable hB
      have hD' : MeasurableSet (w ⁻¹' B) := (Lp.stronglyMeasurable w).measurable hB
      have hD : MeasurableSet D := F.preserves.measurable hD'
      have hMD : @MeasurableSet X (completedPullbackSigma S.measure F.toFun) D :=
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨w ⁻¹' B, hD', rfl⟩)
      have hAD : S.measure (A \ D) = 0 := by
        apply measure_mono_null _ (ae_iff.mp hAe)
        intro x hx he
        exact hx.2 (show (w ∘ F.toFun) x ∈ B from he ▸ hx.1)
      have hDA : S.measure (D \ A) = 0 := by
        apply measure_mono_null _ (ae_iff.mp hAe)
        intro x hx he
        exact hx.2 (show v x ∈ B from he.symm ▸ hx.1)
      have he : A = (A \ D) ∪ (D \ (D \ A)) := by
        ext x
        simp only [Set.mem_union, Set.mem_sdiff]
        tauto
      change @MeasurableSet X (completedPullbackSigma S.measure F.toFun) A
      rw [he]
      exact (hNull (hA.diff hD) hAD).union (hMD.diff (hNull (hD.diff hA) hDA))

/-- The standard Borel realization is generated by the singleton family of
ultrafilters from which its observations were constructed. -/
theorem System.standardGeneratedFactor_isUGenerated (p : Ultrafilter G) :
    (S.standardGeneratedFactor p).IsUGenerated {p} := by
  let A := ultrafilterOperator S.koopmanRep p
  let T := S.standardGeneratedFactor p
  let F := S.standardGeneratedFactorMap p
  let F' := T.generatedFactorMap {p}
  let J := F.pullback.comp F'.pullback
  have hsq : Set.range (⇑(A ^ 2 : Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure)) ⊆
      Set.range J := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨f', hf'⟩ := S.range_ultrafilterOperator_le_standardFactor p ⟨f, rfl⟩
    obtain ⟨f'', hf''⟩ := T.range_ultrafilterOperator_le_generatedFactor_pullback {p}
      (mem_singleton p) ⟨f', rfl⟩
    refine ⟨f'', ?_⟩
    change F.pullback (F'.pullback f'') = (A ^ 2) f
    calc
      _ = F.pullback (ultrafilterOperator T.koopmanRep p f') := congrArg _ hf''
      _ = A (F.pullback f') := F.intertwines_pullback.ultrafilter p f'
      _ = (A ^ 2) f := by rw [hf', pow_two]; rfl
  have hcl := closure_minimal hsq J.isometry.isClosedEmbedding.isClosed_range
  rw [closure_range_sq A (ultrafilterOperator_normal S.koopmanRep p)] at hcl
  have hEval (n : ℕ) :
      @Measurable (G × ℕ → ℂ) ℂ (T.generatedSigma {p}) _ (fun y ↦ y (1, n)) := by
    let w := A (denseSeq _ n)
    let f : (G × ℕ → ℂ) → ℂ := fun y ↦ y (1, n)
    obtain ⟨v, hv⟩ := hcl (subset_closure (show w ∈ Set.range A from ⟨denseSeq _ n, rfl⟩))
    have hv' : F.pullback (F'.pullback v) = w := hv
    have hfA : f ∘ F.toFun = (w : X → ℂ) := by
      funext x
      change w (S.act 1 x) = w x
      rw [S.act_one]
      rfl
    have hW := (Lp.coeFn_compMeasurePreserving (F'.pullback v) F.preserves).trans
      (F.preserves.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v F'.preserves))
    have hA : (w : X → ℂ) =ᵐ[S.measure] fun x ↦ v (F.toFun x) := by
      rw [← hv']
      exact hW
    have hm₀ : @Measurable (G × ℕ → ℂ) ℂ (T.generatedSigma {p}) _ v :=
      (Lp.stronglyMeasurable v).measurable
    have hm : Measurable (fun y : G × ℕ → ℂ ↦ v y) := fun B hB ↦
      T.generatedSigma_le {p} _ (hm₀ hB)
    have hf : Measurable f := measurable_pi_apply (1, n)
    have heq : f =ᵐ[T.measure] fun y : G × ℕ → ℂ ↦ v y := by
      rw [← F.preserves.map_eq]
      apply (ae_map_iff F.preserves.aemeasurable (measurableSet_eq_fun hf hm)).2
      exact (EventuallyEq.of_eq hfA).trans hA
    exact T.generatedSigma_measurable_of_ae_eq {p} hf hm₀ heq
  apply T.isUGenerated_of_generatedSigma_eq
  apply le_antisymm (T.generatedSigma_le {p})
  have hid : @Measurable (G × ℕ → ℂ) (G × ℕ → ℂ) (T.generatedSigma {p}) _ id := by
    apply @Measurable.of_eval _ _ _ (T.generatedSigma {p})
    intro i
    have h := (hEval i.2).comp (T.generatedSigma_act_measurable {p} i.1)
    have he : (fun y ↦ (T.act i.1 y) (1, i.2)) = fun y ↦ y i := by
      funext y
      change y (1 * i.1, i.2) = y i
      rw [one_mul]
    change @Measurable _ _ (T.generatedSigma {p}) _ (fun y ↦ y i)
    rw [← he]
    exact h
  simpa only [measurable_iff_comap_le, MeasurableSpace.comap_id] using hid

/-- The first part of Theorem 5.2, with a concrete standard Borel realization
of the generated factor. -/
theorem theorem5_2_finiteFibres [Countable G] [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (p : Ultrafilter G) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hrigid : S.IsPartiallyRigidAlong p a) :
    let T := S.standardGeneratedFactor p
    let F := S.standardGeneratedFactorMap p
    let κ := (coordinateGraph S.measure F.toFun).condKernel
    ∀ᵐ y ∂T.measure, ∃ s : Finset X, (s : Set X) = (κ y).support ∧
      (κ y) (s : Set X)ᶜ = 0 ∧ (s.card : ℝ≥0∞) * ENNReal.ofReal a ≤ 1 := by
  dsimp only
  let T := S.standardGeneratedFactor p
  let F := S.standardGeneratedFactorMap p
  exact ae_finite_fibre_support_of_partialRigidity F F.conditionalKernel F.comp_conditionalKernel
    F.ae_conditionalKernel_fibre p ha ha₁ hrigid (S.range_ultrafilterOperator_le_standardFactor p)

end Mixing
end
end

/-! ## Mixing.RigidGeneratedSystems -/

section

noncomputable section

namespace Mixing

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

universe u

variable {G : Type*} {X : Type u} [CommGroup G] [MeasurableSpace X]

private theorem norm_mul_l2_le (μ : Measure X) [IsFiniteMeasure μ] (f h : BoundedObservable X) :
    ‖(f.mul h).l2 μ‖ ≤ f.bound * ‖h.l2 μ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(f.mul h).coe_l2 μ, h.coe_l2 μ] with x hx hy
  rw [hx, hy, BoundedObservable.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_le x) (norm_nonneg _)

private theorem dist_mul_l2_le (μ : Measure X) [IsFiniteMeasure μ]
    (f f₀ h h₀ : BoundedObservable X) :
    dist ((f.mul h).l2 μ) ((f₀.mul h₀).l2 μ) ≤
      f.bound * dist (h.l2 μ) (h₀.l2 μ) + h₀.bound * dist (f.l2 μ) (f₀.l2 μ) := by
  let a := f.mul (h.sub h₀)
  let b := h₀.mul (f.sub f₀)
  have he : (f.mul h).l2 μ - (f₀.mul h₀).l2 μ = a.l2 μ + b.l2 μ := by
    rw [← BoundedObservable.l2_sub, ← BoundedObservable.l2_add]
    apply Lp.ext
    filter_upwards [((f.mul h).sub (f₀.mul h₀)).coe_l2 μ, (a.add b).coe_l2 μ] with x hx hy
    rw [hx, hy]
    change f x * h x - f₀ x * h₀ x = f x * (h x - h₀ x) + h₀ x * (f x - f₀ x)
    ring
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, he]
  apply (norm_add_le _ _).trans
  have ha := norm_mul_l2_le μ f (h.sub h₀)
  have hb := norm_mul_l2_le μ h₀ (f.sub f₀)
  rw [BoundedObservable.l2_sub] at ha hb
  exact add_le_add ha hb

private theorem System.koopman_l2_translated (S : System G X) (g : G) (f : BoundedObservable X) :
    S.koopmanRep g (f.l2 S.measure) = (S.translated g f).l2 S.measure :=
  Lp.ext ((S.koopman_ae_observable g f).trans ((S.translated g f).coe_l2 S.measure).symm)

private theorem System.ultrafilter_fixed_mul (S : System G X) (p : Ultrafilter G)
    (f h : BoundedObservable X)
    (hf : ultrafilterOperator S.koopmanRep p (f.l2 S.measure) = f.l2 S.measure)
    (hh : ultrafilterOperator S.koopmanRep p (h.l2 S.measure) = h.l2 S.measure) :
    ultrafilterOperator S.koopmanRep p ((f.mul h).l2 S.measure) = (f.mul h).l2 S.measure := by
  have h₁ := tendsto_orbit_of_ultrafilter_fixed S.koopmanRep p (f.l2 S.measure) hf
  have h₂ := tendsto_orbit_of_ultrafilter_fixed S.koopmanRep p (h.l2 S.measure) hh
  have h₁' := tendsto_iff_dist_tendsto_zero.mp h₁
  have h₂' := tendsto_iff_dist_tendsto_zero.mp h₂
  have hlim : Tendsto (fun g ↦ S.koopmanRep g ((f.mul h).l2 S.measure)) (p : Filter G)
      (𝓝 ((f.mul h).l2 S.measure)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hUpper (g : G) : dist (S.koopmanRep g ((f.mul h).l2 S.measure)) ((f.mul h).l2 S.measure) ≤
        f.bound * dist (S.koopmanRep g (h.l2 S.measure)) (h.l2 S.measure) +
          h.bound * dist (S.koopmanRep g (f.l2 S.measure)) (f.l2 S.measure) := by
      rw [S.koopman_l2_translated g (f.mul h), S.koopman_l2_translated g h, S.koopman_l2_translated g f]
      have he : (S.translated g (f.mul h)).l2 S.measure =
          ((S.translated g f).mul (S.translated g h)).l2 S.measure := by
        apply Lp.ext
        exact ((S.translated g (f.mul h)).coe_l2 S.measure).trans
          (((S.translated g f).mul (S.translated g h)).coe_l2 S.measure).symm
      rw [he]
      simpa only [System.translated_bound] using
        dist_mul_l2_le S.measure (S.translated g f) f (S.translated g h) h
    apply squeeze_zero (fun _ ↦ dist_nonneg) hUpper
    have hd := ((tendsto_const_nhds (x := f.bound)).mul h₂').add
      ((tendsto_const_nhds (x := h.bound)).mul h₁')
    simpa only [mul_zero, add_zero] using hd
  apply ext_inner_left ℂ
  intro k
  exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff S.koopmanRep p k _)
    (((InnerProductSpace.toDual ℂ _ k).continuous.tendsto _).comp hlim)

private theorem System.ultrafilter_fixed_finsetProd {ι : Type*} (S : System G X) (p : Ultrafilter G)
    (s : Finset ι) (f : ι → BoundedObservable X)
    (hf : ∀ i ∈ s, ultrafilterOperator S.koopmanRep p ((f i).l2 S.measure) = (f i).l2 S.measure) :
    ultrafilterOperator S.koopmanRep p ((BoundedObservable.prod s f).l2 S.measure) =
      (BoundedObservable.prod s f).l2 S.measure := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (BoundedObservable.prod ∅ f).l2 S.measure = constantOne S.measure := by
      apply Lp.ext
      filter_upwards [(BoundedObservable.prod ∅ f).coe_l2 S.measure,
        Lp.coeFn_const (p := 2) (μ := S.measure) (1 : ℂ)] with x hx hy
      change constantOne S.measure x = _ at hy
      rw [hx, hy, BoundedObservable.prod_apply, Finset.prod_empty]
      rfl
    rw [he, S.ultrafilterOperator_constantOne]
  | insert i s hi hs =>
    have he : (BoundedObservable.prod (insert i s) f).l2 S.measure =
        ((f i).mul (BoundedObservable.prod s f)).l2 S.measure := by
      apply Lp.ext
      filter_upwards [(BoundedObservable.prod (insert i s) f).coe_l2 S.measure,
        ((f i).mul (BoundedObservable.prod s f)).coe_l2 S.measure] with x hx hy
      rw [hx, hy, BoundedObservable.prod_apply, BoundedObservable.mul_apply,
        BoundedObservable.prod_apply, Finset.prod_insert hi]
    rw [he]
    exact S.ultrafilter_fixed_mul p _ _ (hf i (Finset.mem_insert_self i s))
      (hs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For an idempotent ultrafilter, singleton generation forces the Koopman
ultrafilter operator to be the identity. -/
theorem System.ultrafilterOperator_eq_one_of_generated_idempotent (S : System G X)
    (p : Ultrafilter G) (hp : p * p = p) (hGen : S.IsUGenerated {p}) :
    ultrafilterOperator S.koopmanRep p = 1 := by
  let A := ultrafilterOperator S.koopmanRep p
  let W := (A - 1).ker
  have hprod : S.generatedProducts {p} ⊆ (W : Set (Lp ℂ 2 S.measure)) := by
    rintro _ ⟨n, q, f, hq, rfl⟩
    change A ((S.ultrafilterProduct q f).l2 S.measure) - (S.ultrafilterProduct q f).l2 S.measure = 0
    apply sub_eq_zero.mpr
    apply S.ultrafilter_fixed_finsetProd
    intro i _
    have he : q i = p := hq i
    rw [he, S.l2_ultrafilterTranslate]
    change (A * A) _ = A _
    rw [← ultrafilterOperator_mul, hp]
  have hsub : Submodule.span ℂ (S.generatedProducts {p}) ≤ W := Submodule.span_le.mpr hprod
  have hcl := closure_minimal (show _ ⊆ (W : Set (Lp ℂ 2 S.measure)) from hsub)
    (A - 1).isClosed_ker
  change Dense (Submodule.span ℂ (S.generatedProducts {p}) : Set (Lp ℂ 2 S.measure)) at hGen
  rw [hGen.closure_eq] at hcl
  apply sub_eq_zero.mp
  exact ContinuousLinearMap.ext fun x ↦ (hcl (mem_univ x) : (A - 1) x = 0)

/-- Theorem 1.1(iii). Separability is used for the single rigidity sequence
of the generated factor. -/
theorem theorem1_1_iii [Countable G] (S : System G X) [SeparableSpace (Lp ℂ 2 S.measure)] :
    IsMildlyMixing S.koopmanZeroRep ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (T : System G Y),
        IsRigidRepresentation T.koopmanRep → Disjoint S T := by
  constructor
  · intro h _ _ T hT
    exact disjoint_rigid_of_mildlyMixing S T h hT
  · intro hdis
    apply (isMildlyMixing_iff_isUMixing_freeIdempotents S.koopmanZeroRep).mpr
    intro p hp
    let T := S.generatedFactor {p}
    let F := S.generatedFactorMap {p}
    have hT := T.ultrafilterOperator_eq_one_of_generated_idempotent p hp.2 (lemma8 S {p})
    let _ : SecondCountableTopology (Lp ℂ 2 T.measure) :=
      F.pullback.isometry.isEmbedding.secondCountableTopology
    have hRigid := isRigidRepresentation_of_ultrafilterOperator_eq_one T.koopmanRep p hp.1 hT
    by_contra hn
    have hnMix : ¬ S.IsUMixing {p} := fun h ↦ hn (h p (mem_singleton p))
    obtain ⟨B, hB, h₀, h₁⟩ := S.generatedFactor_nontrivial_of_not_isUMixing hnMix
    exact F.not_disjoint_of_event hB h₀ h₁ (hdis _ T hRigid)

end Mixing
end
end
