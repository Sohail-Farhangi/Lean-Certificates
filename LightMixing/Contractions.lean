module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Tactic.Linarith
public import Mixing.FMZRepresentations
public import Mixing.FMZSystems

@[expose] public section

/-! ## LightMixing.GaussianStrict -/

/-! # Mild mixing and strict contraction of escaping operator limits

The product of the inverse ultrafilter and the original ultrafilter represents
the iterated differences of times used in Lemma 3.2. This avoids subsequence
extraction and also works for noncommutative unitary representations.
-/

section

open Mixing Filter
open scoped InnerProductSpace Mixing Topology

namespace LightMixing

section Unitary

variable {G H : Type*} [Group G] [Countable G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : G →* (H ≃ₗᵢ[ℂ] H))

omit [Countable G] in
theorem limit_norm_le (p : Ultrafilter G) (x : H) : ‖ultrafilterOperator U p x‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖ultrafilterOperator U p‖ * ‖x‖ := (ultrafilterOperator U p).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (ultrafilterOperator_norm_le_one U p) (norm_nonneg _)
    _ = _ := one_mul _

/-- Lemma 3.2 for an arbitrary mildly mixing unitary representation. -/
theorem strict_limit_of_mild (hm : IsMildlyMixing U) (p : Ultrafilter G)
    (hp : p ∈ freeUltrafilters G) (x : H) (hx : x ≠ 0) :
    ‖ultrafilterOperator U p x‖ < ‖x‖ := by
  by_contra! he
  have heq := (limit_norm_le U p x).antisymm he
  let q := inverseUltrafilter p * p
  have hq : q ∈ freeUltrafilters G := mul_mem_freeUltrafilters hp
  have hi : RCLike.re ⟪ultrafilterOperator U q x, x⟫_ℂ = ‖x‖ ^ 2 := by
    dsimp only [q]
    rw [ultrafilterOperator_mul, ultrafilterOperator_inverse]
    change RCLike.re ⟪(ultrafilterOperator U p).adjoint (ultrafilterOperator U p x), x⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq (𝕜 := ℂ), heq]
  have hfix : ultrafilterOperator U q x = x := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hsq : ‖ultrafilterOperator U q x - x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hi]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (limit_norm_le U q x) 2]
    nlinarith [norm_nonneg (ultrafilterOperator U q x - x)]
  exact hx (hm x (isRigidVector_of_ultrafilter_fixed U q hq x hfix))

/-- The strict norm property also detects mild mixing. -/
theorem mild_iff_strict_limit :
    IsMildlyMixing U ↔ ∀ p ∈ freeUltrafilters G, ∀ x : H, x ≠ 0 →
      ‖ultrafilterOperator U p x‖ < ‖x‖ := by
  refine ⟨strict_limit_of_mild U, ?_⟩
  rintro h x ⟨g, hg, hx⟩
  obtain ⟨p, hp, he⟩ := exists_freeIdempotent_fixed_of_rigidAlong U g hg x hx
  by_contra hne
  have hlt := h p hp.1 x hne
  rw [he] at hlt
  exact (lt_irrefl ‖x‖) hlt

end Unitary

/-- Lemma 3.2 applied to the Koopman representation on centered functions. -/
theorem lemma3_2 {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X]
    (S : Mixing.System G X) (hm : IsMildlyMixing S.koopmanZeroRep) (p : Ultrafilter G)
    (hp : p ∈ freeUltrafilters G) (f : meanZero S.measure) (hf : f ≠ 0) :
    ‖ultrafilterOperator S.koopmanZeroRep p f‖ < ‖f‖ :=
  strict_limit_of_mild _ hm p hp f hf

end LightMixing
end

/-! ## LightMixing.GaussianLaplace -/

/-! # Uniqueness of laws of random linear functionals by Laplace transforms -/

section

open MeasureTheory ProbabilityTheory Set Filter

namespace LightMixing.Gaussian

noncomputable section

variable {Ω Ω' I V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [AddCommGroup V] [Module ℝ V]

/-- Linearity holds almost everywhere separately for each fixed pair of
arguments. No simultaneous conull set over the whole Hilbert space is needed. -/
structure LinearField (μ : Measure Ω) (X : V → Ω → ℝ) : Prop where
  meas : ∀ v, Measurable (X v)
  add : ∀ u v, ∀ᵐ ω ∂μ, X (u + v) ω = X u ω + X v ω
  smul : ∀ (c : ℝ) v, ∀ᵐ ω ∂μ, X (c • v) ω = c * X v ω

variable {μ : Measure Ω} {ν : Measure Ω'} {X : V → Ω → ℝ} {Y : V → Ω' → ℝ}

theorem LinearField.ac (h : LinearField μ X) {ρ : Measure Ω} (hρ : ρ ≪ μ) :
    LinearField ρ X where
  meas := h.meas
  add a b := hρ.ae_le (h.add a b)
  smul c b := hρ.ae_le (h.smul c b)

theorem LinearField.zero (h : LinearField μ X) : ∀ᵐ ω ∂μ, X 0 ω = 0 := by
  simpa using h.smul 0 0

theorem LinearField.sum (h : LinearField μ X) (s : Finset I) (v : I → V) :
    ∀ᵐ ω ∂μ, X (∑ i ∈ s, v i) ω = ∑ i ∈ s, X (v i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih =>
    filter_upwards [ih, h.add (v i) (∑ j ∈ s, v j)] with ω hω ha
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hω]

theorem LinearField.dual [Fintype I] [DecidableEq I] (h : LinearField μ X)
    (v : I → V) (L : StrongDual ℝ (I → ℝ)) :
    ∀ᵐ ω ∂μ, L (fun i ↦ X (v i) ω) =
      X (∑ i, L (Pi.single i 1) • v i) ω := by
  filter_upwards [h.sum Finset.univ (fun i ↦ L (Pi.single i 1) • v i),
    ae_all_iff.mpr (fun i : I ↦ h.smul (L (Pi.single i 1)) (v i))] with ω hs hm
  have he : (fun i ↦ X (v i) ω) = ∑ i, X (v i) ω • (Pi.single i 1 : I → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, hs]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hm, map_smul, smul_eq_mul, mul_comm]

/-- Equality of all finite exponential moments gives equality of all coordinate
laws, using uniqueness of finite-dimensional Fourier transforms. -/
theorem law_eq_of_exp [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : LinearField μ X) (hY : LinearField ν Y)
    (hp : ∀ v, 0 < ∫ ω, Real.exp (X v ω) ∂μ)
    (he : ∀ v, (∫ ω, Real.exp (X v ω) ∂μ) = ∫ ω, Real.exp (Y v ω) ∂ν)
    (a : I → V) :
    μ.map (fun ω i ↦ X (a i) ω) = ν.map (fun ω i ↦ Y (a i) ω) := by
  classical
  let Z := fun ω i ↦ X (a i) ω
  let Z' := fun ω i ↦ Y (a i) ω
  have mZ : Measurable Z := Measurable.of_eval fun i ↦ hX.meas (a i)
  have mZ' : Measurable Z' := Measurable.of_eval fun i ↦ hY.meas (a i)
  let F (s : Finset I) := (ν.map Z').map (s.restrict (π := fun _ ↦ ℝ))
  have : ∀ s : Finset I, IsFiniteMeasure (F s) := fun _ ↦ by unfold F; infer_instance
  refine IsProjectiveLimit.unique (α := fun _ : I ↦ ℝ) (P := F) ?_ (fun _ ↦ rfl)
  intro s
  unfold F
  rw [Measure.map_map s.measurable_restrict mZ, Measure.map_map s.measurable_restrict mZ']
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (s.measurable_restrict.comp mZ),
    Measure.map_map L.continuous.measurable (s.measurable_restrict.comp mZ')]
  let b : s → V := fun i ↦ a i
  let w := ∑ i : s, L (Pi.single i 1) • b i
  have hmx : L ∘ s.restrict ∘ Z =ᵐ[μ] X w := hX.dual b L
  have hmy : L ∘ s.restrict ∘ Z' =ᵐ[ν] Y w := hY.dual b L
  rw [Measure.map_congr hmx, Measure.map_congr hmy,
    ← complexMGF_mul_I (hX.meas w).aemeasurable,
    ← complexMGF_mul_I (hY.meas w).aemeasurable]
  have eqx (t : ℝ) : mgf (X w) μ t = ∫ ω, Real.exp (X (t • w) ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hX.smul t w] with ω hω
    rw [hω]
  have eqy (t : ℝ) : mgf (Y w) ν t = ∫ ω, Real.exp (Y (t • w) ω) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hY.smul t w] with ω hω
    rw [hω]
  have hmg : mgf (X w) μ = mgf (Y w) ν :=
    funext fun t ↦ (eqx t).trans ((he _).trans (eqy t).symm)
  have hn : μ = 0 ↔ ν = 0 := by
    have h := hp w
    have h' := (he w) ▸ h
    constructor <;> intro hz
    · simp [hz] at h
    · simp [hz] at h'
  have hd : integrableExpSet (X w) μ = univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun ω ↦ Real.exp (t * X w ω)) μ
    by_contra hni
    exact (hp _).ne' ((eqx t).symm.trans (integral_undef hni))
  exact eqOn_complexMGF_of_mgf' hmg hn (by simp [hd])

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianShift -/

/-! # Dense defect shifts and positivity of couplings

The joint shift argument uses the defect operator itself in place of its square
root. A tilt in the pair of directions (a, -P* a) moves the first marginal
by (I - PP*)a and leaves the second marginal unchanged.
-/

section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace LightMixing
namespace Gaussian

noncomputable section

section Defect

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

def defect (P : E →L[𝕜] E) : E →L[𝕜] E := 1 - P.comp P.adjoint

theorem defect_dense (P : E →L[𝕜] E) (h : ∀ x : E, x ≠ 0 → ‖P x‖ < ‖x‖) :
    DenseRange (defect P) := by
  have hop : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    by_cases hx : x = 0
    · simp [hx]
    exact (h x hx).le
  have hadj : (defect P).adjoint = defect P := by
    rw [defect, map_sub, ContinuousLinearMap.adjoint_one,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  change Dense (↑(defect P).range : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      ContinuousLinearMap.orthogonal_range, hadj]
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro x hx
  change x - P (P.adjoint x) = 0 at hx
  have he := sub_eq_zero.mp hx
  by_cases hz : P.adjoint x = 0
  · rwa [hz, map_zero] at he
  have hnorm : ‖P.adjoint x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖P.adjoint‖ * ‖x‖ := P.adjoint.le_opNorm x
      _ = ‖P‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = _ := one_mul _
  exact False.elim ((h _ hz).not_ge (hnorm.trans_eq (congrArg norm he)))

end Defect

section Measures

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The largest null set of ν, modulo μ, given by the singular part of μ. -/
theorem maximal_null (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ S : Set X, MeasurableSet S ∧ ν S = 0 ∧
      ∀ A : Set X, ν A = 0 → A ≤ᵐ[μ] S := by
  obtain ⟨T, hT, hs, hz⟩ := μ.mutuallySingular_singularPart ν
  refine ⟨Tᶜ, hT.compl, hz, ?_⟩
  intro A hA
  rw [ae_le_set]
  have h1 : μ.singularPart ν (A \ Tᶜ) = 0 :=
    measure_mono_null (by simp [inter_subset_right]) hs
  have h2 : ν.withDensity (μ.rnDeriv ν) (A \ Tᶜ) = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_mono_null sdiff_subset hA)
  rw [Measure.haveLebesgueDecomposition_add μ ν, Measure.add_apply, h1, h2, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A coupling with nonsingular defect shifts has strictly positive mass on
all positive rectangles if the marginal shift probabilities are continuous
and separate nonconstant events. -/
theorem positive_rectangles
    (P : E →L[ℝ] E) (hP : ∀ x : E, x ≠ 0 → ‖P x‖ < ‖x‖)
    (μ : Measure X) (ν : Measure Y) (q : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure q]
    (fst : MeasurePreserving Prod.fst q μ) (snd : MeasurePreserving Prod.snd q ν)
    (τ : E → X → X)
    (hinv : ∀ a x, τ (-a) (τ a x) = x)
    (hm : ∀ a, QuasiMeasurePreserving (τ a) μ μ)
    (hc : ∀ A : Set X, MeasurableSet A → Continuous (fun a ↦ μ (τ a ⁻¹' A)))
    (hsep : ∀ A : Set X, MeasurableSet A → (∀ a, μ (τ a ⁻¹' A) = μ A) →
      μ A = 0 ∨ μ Aᶜ = 0)
    (hshift : ∀ a, QuasiMeasurePreserving (Prod.map (τ (defect P a)) id) q q)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ A) (hb : 0 < ν B) :
    0 < q (A ×ˢ B) := by
  by_contra! hab
  let ξ := (q.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hξ (C : Set X) (hC : MeasurableSet C) : ξ C = q (C ×ˢ B) := by
    rw [show ξ = _ from rfl, Measure.map_apply measurable_fst hC,
      Measure.restrict_apply (measurable_fst hC)]
    rfl
  obtain ⟨S, hS, hnull, hmax⟩ := maximal_null μ ξ
  have hsq : q (S ×ˢ B) = 0 := (hξ S hS).symm.trans hnull
  have hsub (a : E) : τ (defect P a) ⁻¹' S ≤ᵐ[μ] S := by
    apply hmax
    rw [hξ _ ((hm _).measurable hS)]
    have h := (hshift a).absolutelyContinuous hsq
    rw [Measure.map_apply (hshift a).measurable (hS.prod hB)] at h
    exact h
  have heq (a : E) : μ (τ (defect P a) ⁻¹' S) = μ S := by
    apply measure_congr
    have hn := hsub (-a)
    rw [map_neg] at hn
    have hneg : ∀ᵐ x ∂μ, τ (-(defect P a)) x ∈ S → x ∈ S := hn
    filter_upwards [hsub a, (hm (defect P a)).ae hneg] with x hf hr
    exact propext ⟨hf, fun hx ↦ hr (by rwa [hinv])⟩
  have hall : (fun a ↦ μ (τ a ⁻¹' S)) = fun _ : E ↦ μ S :=
    (defect_dense P hP).equalizer (hc S hS) continuous_const (funext heq)
  rcases hsep S hS (congrFun hall) with hs | hs
  · have hAS : A ≤ᵐ[μ] S := hmax A (by rw [hξ A hA]; exact nonpos_iff_eq_zero.mp hab)
    exact ha.not_ge ((measure_mono_ae hAS).trans_eq hs)
  · have he : q (Prod.fst ⁻¹' Sᶜ) = 0 := (fst.measure_preimage hS.compl.nullMeasurableSet).trans hs
    have hcov : Prod.snd ⁻¹' B ⊆ (S ×ˢ B) ∪ (Prod.fst ⁻¹' Sᶜ) := by
      intro z hz
      by_cases h : z.1 ∈ S
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr h
    exact hb.ne' ((snd.measure_preimage hB.nullMeasurableSet).symm.trans
      (measure_mono_null hcov (measure_union_null hsq he)))

end Measures
end
end Gaussian
end LightMixing
end

/-! ## LightMixing.GaussianTilt -/

/-! # Exponential tilting of real linear Gaussian fields -/

section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {Ω I V : Type*} [MeasurableSpace Ω] [AddCommGroup V] [Module ℝ V]

/-- A field with a specified log-Laplace transform. -/
structure FieldLaw (μ : Measure Ω) (X : V → Ω → ℝ) (Q : V → ℝ)
    : Prop extends LinearField μ X where
  laplace : ∀ v, (∫ ω, Real.exp (X v ω) ∂μ) = Real.exp (Q v)

variable {μ : Measure Ω} {X : V → Ω → ℝ} {Q : V → ℝ}

def tilt (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (f ω - c)))

theorem tilt_ac (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) : tilt μ f c ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem FieldLaw.exp_int (h : FieldLaw μ X Q) (v : V) :
    Integrable (fun ω ↦ Real.exp (X v ω)) μ := by
  by_contra hni
  exact (Real.exp_pos _).ne' ((h.laplace v).symm.trans (integral_undef hni))

theorem FieldLaw.tilt_finite (h : FieldLaw μ X Q) (v : V) :
    IsFiniteMeasure (tilt μ (X v) (Q v)) := by
  have hi : Integrable (fun ω ↦ Real.exp (X v ω - Q v)) μ := by
    simp_rw [Real.exp_sub]
    exact (h.exp_int v).div_const _
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem FieldLaw.tilt_exp (h : FieldLaw μ X Q) (v w : V) :
    (∫ ω, Real.exp (X w ω) ∂tilt μ (X v) (Q v)) = Real.exp (Q (v+w) - Q v) := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    (f := fun ω ↦ ENNReal.ofReal (Real.exp (X v ω - Q v)))
    (((h.meas v).sub measurable_const).exp.ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [Real.exp_sub, ← h.laplace (v + w), ← integral_div]
  apply integral_congr_ae
  filter_upwards [h.add v w] with ω ha
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ha,
    Real.exp_add, Real.exp_sub, div_mul_eq_mul_div]

theorem LinearField.translate (h : LinearField μ X) (ℓ : V →ₗ[ℝ] ℝ) :
    LinearField μ (fun v ω ↦ X v ω + ℓ v) where
  meas v := (h.meas v).add measurable_const
  add a b := by
    filter_upwards [h.add a b] with ω ha
    rw [ha, map_add]
    ring
  smul c b := by
    filter_upwards [h.smul c b] with ω hs
    rw [hs, map_smul, smul_eq_mul, mul_add]

/-- The law of the translated field equals the original field's law
under the normalized exponential tilt. -/
theorem FieldLaw.translation [IsFiniteMeasure μ] (h : FieldLaw μ X Q)
    (v : V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ w, Q (v+w) - Q v = Q w + ℓ w) (a : I → V) :
    μ.map (fun ω i ↦ X (a i) ω + ℓ (a i)) =
      (tilt μ (X v) (Q v)).map (fun ω i ↦ X (a i) ω) := by
  have := h.tilt_finite v
  symm
  refine law_eq_of_exp (h.toLinearField.ac (tilt_ac _ _ _))
    (h.toLinearField.translate ℓ) (fun w ↦ by rw [h.tilt_exp]; exact Real.exp_pos _) ?_ a
  intro w
  rw [h.tilt_exp, hℓ, Real.exp_add, ← h.laplace, ← integral_mul_const]
  simp only [Real.exp_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Path (E : Type*) := E → ℝ

def coord (h : E) (x : Path E) := x h

def Isonormal (μ : Measure (Path E)) : Prop :=
  FieldLaw μ coord (fun h ↦ ‖h‖ ^ 2 / 2)

def shift (v : E) (x : Path E) : Path E := fun h ↦ x h + ⟪h,v⟫_ℝ

theorem shift_meas (v : E) : Measurable (shift v) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const

theorem shift_neg (v : E) (x : Path E) : shift (-v) (shift v x) = x := by
  funext i
  simp [shift]

variable {γ : Measure (Path E)} [IsFiniteMeasure γ]

theorem Isonormal.translation (h : Isonormal γ) (v : E) :
    γ.map (shift v) = tilt γ (coord v) (‖v‖^2 / 2) := by
  let ℓ : E →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hl (w : E) : ℓ w = ⟪w,v⟫_ℝ := real_inner_comm w v
  have ht := FieldLaw.translation h v ℓ (by
    intro w
    rw [norm_add_sq_real, hl, real_inner_comm v w]
    ring) id
  simp only [id_eq, hl, coord] at ht
  rw [show (fun x : Path E ↦ fun i ↦ x i) = id from rfl, Measure.map_id] at ht
  exact ht

theorem Isonormal.nonsingular (h : Isonormal γ) (v : E) :
    QuasiMeasurePreserving (shift v) γ γ := by
  refine ⟨shift_meas _, ?_⟩
  rw [h.translation]
  exact tilt_ac _ _ _

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianJoint -/

/-! # Defect translations in a joint Gaussian law -/

section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pairCoord (v : E × E) (z : Path E × Path E) := z.1 v.1 + z.2 v.2

def quadratic (P : E →L[ℝ] E) (v : E × E) :=
  ‖v.1‖ ^ 2 / 2 + ‖v.2‖ ^ 2 / 2 + ⟪v.1, P v.2⟫_ℝ

/-- The joint Gaussian distribution specified by its cross-covariance operator.
Taking zero in either argument gives the standard isonormal marginal law. -/
structure Coupling (P : E →L[ℝ] E) (γ : Measure (Path E))
    (q : Measure (Path E × Path E)) : Prop where
  fst : MeasurePreserving Prod.fst q γ
  snd : MeasurePreserving Prod.snd q γ
  laplace : ∀ h k, (∫ z, Real.exp (z.1 h + z.2 k) ∂q) = Real.exp (quadratic P (h,k))

variable {P : E →L[ℝ] E} {γ : Measure (Path E)} {q : Measure (Path E × Path E)}

theorem Coupling.law (hq : Coupling P γ q) (h : Isonormal γ) :
    FieldLaw q pairCoord (quadratic P) where
  meas v := ((measurable_pi_apply v.1).comp measurable_fst).add
    ((measurable_pi_apply v.2).comp measurable_snd)
  add u v := by
    filter_upwards [hq.fst.quasiMeasurePreserving.ae (LinearField.add h.toLinearField u.1 v.1),
      hq.snd.quasiMeasurePreserving.ae (LinearField.add h.toLinearField u.2 v.2)] with z hf hs
    simp only [pairCoord, Prod.fst_add, Prod.snd_add]
    simp only [coord] at hf hs
    rw [hf, hs]
    ring
  smul c v := by
    filter_upwards [hq.fst.quasiMeasurePreserving.ae (LinearField.smul h.toLinearField c v.1),
      hq.snd.quasiMeasurePreserving.ae (LinearField.smul h.toLinearField c v.2)] with z hf hs
    simp only [pairCoord, Prod.smul_fst, Prod.smul_snd]
    simp only [coord] at hf hs
    rw [hf, hs, mul_add]
  laplace v := hq.laplace _ _

def encode : E ⊕ E → E × E := Sum.elim (fun v ↦ (v,0)) (fun v ↦ (0,v))

def decode (x : E ⊕ E → ℝ) : Path E × Path E :=
  (fun h ↦ x (.inl h), fun k ↦ x (.inr k))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem decode_meas : Measurable (decode (E := E)) :=
  (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i : E ⊕ E)).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i : E ⊕ E))

theorem Coupling.decode_ae (hq : Coupling P γ q) (h : Isonormal γ) :
    ∀ᵐ z ∂q, z.1 0 = 0 ∧ z.2 0 = 0 :=
  (hq.fst.quasiMeasurePreserving.ae (LinearField.zero h.toLinearField)).and
    (hq.snd.quasiMeasurePreserving.ae (LinearField.zero h.toLinearField))

variable [CompleteSpace E]

def offset (P : E →L[ℝ] E) (a : E) : E × E →ₗ[ℝ] ℝ :=
  (innerSL ℝ (defect P a)).toLinearMap.comp (LinearMap.fst ℝ E E)

theorem offset_eq (P : E →L[ℝ] E) (a : E) (v : E × E) :
    offset P a v = ⟪v.1, defect P a⟫_ℝ := real_inner_comm _ _

theorem quadratic_diff (P : E →L[ℝ] E) (a : E) (w : E × E) :
    quadratic P ((a,-P.adjoint a) + w) - quadratic P (a,-P.adjoint a) =
      quadratic P w + offset P a w := by
  simp only [offset_eq, quadratic, defect, Prod.fst_add, Prod.snd_add, norm_add_sq_real,
    map_neg, map_add, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, inner_sub_right]
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm w.1 a]
  ring

/-- Tilting by the pair (a, −P* a) leaves the second coordinate fixed in law. -/
theorem Coupling.defect_nonsingular [IsFiniteMeasure q]
    (hq : Coupling P γ q) (h : Isonormal γ) (a : E) :
    QuasiMeasurePreserving (Prod.map (shift (defect P a)) id) q q := by
  refine ⟨(shift_meas _).prodMap measurable_id, ?_⟩
  let v := (a, -P.adjoint a)
  let q' := tilt q (pairCoord v) (quadratic P v)
  have hac : q' ≪ q := tilt_ac _ _ _
  have hl := hq.law h
  let F (z : Path E × Path E) (i : E ⊕ E) := pairCoord (encode i) z
  let G (z : Path E × Path E) (i : E ⊕ E) := F z i + offset P a (encode i)
  have mF : Measurable F := Measurable.of_eval fun i ↦ hl.meas (encode i)
  have mG : Measurable G := Measurable.of_eval fun i ↦ (hl.meas (encode i)).add measurable_const
  have he : q.map G = q'.map F := hl.translation v _ (quadratic_diff P a) encode
  have hd := congrArg (fun m : Measure (E ⊕ E → ℝ) ↦ m.map decode) he
  change (q.map G).map decode = (q'.map F).map decode at hd
  rw [Measure.map_map decode_meas mG, Measure.map_map decode_meas mF] at hd
  have hG : decode ∘ G =ᵐ[q] Prod.map (shift (defect P a)) id := by
    filter_upwards [hq.decode_ae h] with z hz
    ext i <;> simp [decode, G, F, encode, offset_eq, pairCoord, hz.1, hz.2, shift]
  have hF : decode ∘ F =ᵐ[q'] id := by
    filter_upwards [hac.ae_le (hq.decode_ae h)] with z hz
    ext i <;> simp [decode, F, encode, pairCoord, hz.1, hz.2]
  rw [Measure.map_congr hG, Measure.map_congr hF, Measure.map_id] at hd
  rwa [hd]

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianVectors -/

/-! # Exponential vectors and separation of Gaussian events -/

section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace LightMixing.Gaussian

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {X : E → Ω → ℝ}

def normalizedExp (X : E → Ω → ℝ) (v : E) (ω : Ω) :=
  Real.exp (X v ω - ‖v‖ ^ 2 / 2)

variable (h : FieldLaw μ X (fun v ↦ ‖v‖ ^ 2 / 2))

include h in
theorem vector_integral (v w : E) :
    (∫ ω, normalizedExp X v ω * normalizedExp X w ω ∂μ) = Real.exp ⟪v,w⟫_ℝ := by
  have he : (fun ω ↦ normalizedExp X v ω * normalizedExp X w ω) =ᵐ[μ]
      fun ω ↦ Real.exp (X (v+w) ω) / Real.exp (‖v‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2) := by
    filter_upwards [h.add v w] with ω hω
    rw [normalizedExp, normalizedExp, ← Real.exp_add, ← Real.exp_sub, hω]
    congr 1
    ring
  rw [integral_congr_ae he, integral_div, h.laplace, ← Real.exp_sub, norm_add_sq_real]
  congr 1
  ring

include h in
theorem vector_memLp (v : E) : MemLp (normalizedExp X v) 2 μ := by
  have hm : Measurable (normalizedExp X v) := ((h.meas v).sub measurable_const).exp
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [pow_two]
  by_contra hni
  exact (Real.exp_pos _).ne' ((vector_integral h v v).symm.trans (integral_undef hni))

def vector (v : E) : Lp ℝ 2 μ := (vector_memLp h v).toLp _

theorem vector_ae (v : E) : (vector h v : Ω → ℝ) =ᵐ[μ] normalizedExp X v :=
  (vector_memLp h v).coeFn_toLp

/-- The Gaussian kernel is the Gram matrix of the exponential vectors. -/
theorem inner_vector (v w : E) :
    ⟪vector h v, vector h w⟫_ℝ = Real.exp ⟪v,w⟫_ℝ := by
  rw [L2.inner_def, ← vector_integral h v w]
  apply integral_congr_ae
  filter_upwards [vector_ae h v, vector_ae h w] with ω hv hw
  rw [hv, hw, Real.inner_apply, mul_comm]

theorem continuous_vector : Continuous (vector h) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have he (v : E) : ‖vector h v - vector h w‖ =
      Real.sqrt (Real.exp ⟪v,v⟫_ℝ + Real.exp ⟪w,w⟫_ℝ - 2 * Real.exp ⟪v,w⟫_ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (vector h v - vector h w)), norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vector, inner_vector,
      inner_vector]
    congr 1
    ring
  simp_rw [he]
  have ht := ContinuousAt.tendsto (x := w) (f := fun v ↦
    Real.sqrt (Real.exp ⟪v,v⟫_ℝ + Real.exp ⟪w,w⟫_ℝ - 2 * Real.exp ⟪v,w⟫_ℝ)) (by fun_prop)
  simpa [two_mul] using ht

variable {γ : Measure (Path E)} [IsFiniteMeasure γ]

theorem Isonormal.shift_real (hg : Isonormal γ) {A : Set (Path E)}
    (hA : MeasurableSet A) (v : E) :
    γ.real (shift v ⁻¹' A) = ∫ x in A, normalizedExp coord v x ∂γ := by
  have hm : Measurable (normalizedExp coord v) := ((hg.meas v).sub measurable_const).exp
  unfold Measure.real
  rw [← Measure.map_apply (shift_meas v) hA, hg.translation, tilt, withDensity_apply _ hA]
  change (∫⁻ x in A, ENNReal.ofReal (normalizedExp coord v x) ∂γ).toReal = _
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hm.aestronglyMeasurable).symm

theorem Isonormal.shift_continuous (hg : Isonormal γ) (A : Set (Path E))
    (hA : MeasurableSet A) : Continuous (fun v ↦ γ (shift v ⁻¹' A)) := by
  let u := indicatorConstLp 2 hA (measure_ne_top γ A) (1 : ℝ)
  have he : (fun v ↦ γ (shift v ⁻¹' A)) = fun v ↦ ENNReal.ofReal ⟪u, vector hg v⟫_ℝ := by
    funext v
    rw [show ⟪u, vector hg v⟫_ℝ = _ from
      L2.inner_indicatorConstLp_one hA (measure_ne_top γ A) (vector hg v),
      integral_congr_ae (ae_restrict_of_ae (vector_ae hg v)), ← hg.shift_real hA,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he]
  apply ENNReal.continuous_ofReal.comp
  exact continuous_const.inner (continuous_vector hg)

theorem Isonormal.shift_separates (hg : Isonormal γ) (A : Set (Path E))
    (hA : MeasurableSet A) (he : ∀ v, γ (shift v ⁻¹' A) = γ A) :
    γ A = 0 ∨ γ Aᶜ = 0 := by
  by_cases hz : γ A = 0
  · exact Or.inl hz
  right
  have hpos : 0 < (γ A).toReal := ENNReal.toReal_pos hz (measure_ne_top _ _)
  have ha (v : E) :
      (∫ x in A, Real.exp (coord v x) ∂γ) = (γ A).toReal * Real.exp (‖v‖^2 / 2) := by
    have ht := hg.shift_real hA v
    simp only [Measure.real, he, normalizedExp, Real.exp_sub] at ht
    rw [integral_div] at ht
    exact (div_eq_iff (Real.exp_pos _).ne').mp ht.symm
  have : IsFiniteMeasure (γ A • γ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  have hr : γ.restrict A ≪ γ := Measure.restrict_le_self.absolutelyContinuous
  have hs : γ A • γ ≪ γ := by
    intro S hS
    rw [Measure.smul_apply, smul_eq_mul, hS, mul_zero]
  have hEq : γ.restrict A = γ A • γ := by
    have ht := law_eq_of_exp (hg.toLinearField.ac hr) (hg.toLinearField.ac hs)
      (fun v ↦ by rw [ha]; exact mul_pos hpos (Real.exp_pos _)) (fun v ↦ by
        rw [ha, integral_smul_measure, FieldLaw.laplace hg, smul_eq_mul]) id
    change (γ.restrict A).map id = (γ A • γ).map id at ht
    rwa [Measure.map_id, Measure.map_id] at ht
  have hk := congrArg (fun m : Measure (Path E) ↦ m Aᶜ) hEq
  simp only [Measure.restrict_apply hA.compl, compl_inter_self, measure_empty,
    Measure.smul_apply, smul_eq_mul] at hk
  exact (mul_eq_zero.mp hk.symm).resolve_left hz

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianPositive -/

/-! # Strict Gaussian contractions are positivity improving -/

section

open MeasureTheory Set

namespace LightMixing

open Gaussian

/-- Lemma 3.1 in its event form. For a Gaussian coupling with cross-covariance
P, the mass of a rectangle is the matrix coefficient of Γ(P) between the
indicator functions. The norm inequality is pointwise in nonzero vectors. -/
theorem lemma3_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E}
    (hP : ∀ x : E, x ≠ 0 → ‖P x‖ < ‖x‖)
    {γ : Measure (Gaussian.Path E)} {q : Measure (Gaussian.Path E × Gaussian.Path E)}
    [IsFiniteMeasure γ] [IsFiniteMeasure q] (hg : Isonormal γ) (hq : Coupling P γ q)
    {A B : Set (Gaussian.Path E)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < γ A) (hb : 0 < γ B) : 0 < q (A ×ˢ B) :=
  positive_rectangles P hP γ γ q hq.fst hq.snd shift shift_neg hg.nonsingular
    hg.shift_continuous hg.shift_separates (hq.defect_nonsingular hg) hA hB ha hb

end LightMixing
end
