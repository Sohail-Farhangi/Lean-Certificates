module

public import LightMixing.Contractions
public import LightMixing.SupportFactors
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mixing.FMZSystems

@[expose] public section

/-! ## LightMixing.GaussianReal -/

/-! # The real part of a unitary representation -/

section

open MeasureTheory Filter Mixing
open scoped InnerProductSpace Topology ComplexConjugate

namespace LightMixing.Gaussian

noncomputable section

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : G →* (H ≃ₗᵢ[ℂ] H)}

attribute [local instance] InnerProductSpace.complexToReal

/-- A compatible conjugation picks out a real form of the representation. -/
structure RealForm (U : G →* (H ≃ₗᵢ[ℂ] H)) where
  J : H → H
  inv : Function.Involutive J
  inner : ∀ u v, ⟪J u,J v⟫_ℂ = conj ⟪u,v⟫_ℂ
  comm : ∀ g u, J (U g u) = U g (J u)

namespace RealForm

variable (C : RealForm U)

theorem ext {u v : H} (h : ∀ w, ⟪C.J w,u⟫_ℂ = ⟪C.J w,v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ
  intro w
  simpa only [C.inv w] using h (C.J w)

theorem add (u v : H) : C.J (u+v) = C.J u + C.J v := by
  apply C.ext
  intro w
  rw [C.inner, inner_add_right, inner_add_right, C.inner, C.inner, map_add]

theorem smul (a : ℂ) (u : H) : C.J (a • u) = conj a • C.J u := by
  apply C.ext
  intro w
  rw [C.inner, inner_smul_right, inner_smul_right, C.inner, map_mul]

theorem isometry : Isometry C.J := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have he : C.J (x-y) = C.J x - C.J y := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y, C.add, C.smul]
    simp [sub_eq_add_neg]
  rw [← he]
  have hi := C.inner (x-y) (x-y)
  have hre : ‖C.J (x-y)‖ ^ 2 = ‖x-y‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hi]
    exact Complex.conj_re _
  nlinarith [norm_nonneg (C.J (x-y)), norm_nonneg (x-y)]

def real : Submodule ℝ H where
  carrier := {x | C.J x = x}
  add_mem' := by
    intro u v hu hv
    exact (C.add u v).trans (congrArg₂ (· + ·) hu hv)
  zero_mem' := by simpa using C.smul 0 0
  smul_mem' := by
    intro c u hu
    change C.J (c • u) = c • u
    rw [← Complex.coe_smul, C.smul, Complex.conj_ofReal, show C.J u = u from hu]

instance real_complete [CompleteSpace H] : CompleteSpace C.real :=
  (isClosed_eq C.isometry.continuous continuous_id).completeSpace_coe

def restrict (g : G) : C.real ≃ₗᵢ[ℝ] C.real where
  toFun x := ⟨U g x, (C.comm g x).trans (congrArg (U g) x.property)⟩
  invFun x := ⟨U g⁻¹ x, (C.comm g⁻¹ x).trans (congrArg (U g⁻¹) x.property)⟩
  left_inv x := by
    apply Subtype.ext
    change U g⁻¹ (U g x) = x
    change (U g⁻¹ * U g) x.val = x.val
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    apply Subtype.ext
    change U g (U g⁻¹ x) = x
    change (U g * U g⁻¹) x.val = x.val
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' x y := Subtype.ext (map_add (U g) x.val y.val)
  map_smul' c x := by
    apply Subtype.ext
    change U g (c • x.val) = c • U g x.val
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  norm_map' x := (U g).norm_map x.val

def rep : G →* (C.real ≃ₗᵢ[ℝ] C.real) where
  toFun := C.restrict
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change U 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change U (g*h) x = U g (U h x)
    rw [map_mul]
    rfl

variable [CompleteSpace H] (p : Ultrafilter G)

theorem comm_limit (x : H) : C.J (ultrafilterOperator U p x) = ultrafilterOperator U p (C.J x) := by
  apply C.ext
  intro y
  rw [C.inner]
  have ht := (Complex.continuous_conj.tendsto _).comp (tendsto_ultrafilterOperator_coeff U p y x)
  refine tendsto_nhds_unique ?_ (tendsto_ultrafilterOperator_coeff U p (C.J y) (C.J x))
  refine ht.congr ?_
  intro g
  rw [Function.comp_apply, ← C.comm, C.inner]

def lim : C.real →L[ℝ] C.real :=
  ((ultrafilterOperator U p).restrictScalars ℝ).restrict <| fun x hx ↦
    (C.comm_limit p x).trans (congrArg (ultrafilterOperator U p) hx)

theorem limit_coeff (v w : C.real) :
    Tendsto (fun g ↦ ⟪v, C.rep g w⟫_ℝ) (p : Filter G) (𝓝 ⟪v, C.lim p w⟫_ℝ) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_ultrafilterOperator_coeff U p v.val w.val)

def sym (x : H) : C.real := ⟨x + C.J x, by
  change C.J (x + C.J x) = _
  rw [C.add, C.inv x, add_comm]⟩

omit [CompleteSpace H] in
theorem sym_eq_zero (x : H) (hx : C.sym x = 0) (hi : C.sym (Complex.I • x) = 0) :
    x = 0 := by
  have h₁ : x + C.J x = 0 := congrArg Subtype.val hx
  have h₂ : Complex.I • x + C.J (Complex.I • x) = 0 := congrArg Subtype.val hi
  rw [C.smul, Complex.conj_I, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h₂
  have he := sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero)
  rw [← he, ← two_smul ℂ] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (by norm_num)

theorem sym_lim (x : H) : C.lim p (C.sym x) = C.sym (ultrafilterOperator U p x) := by
  apply Subtype.ext
  change ultrafilterOperator U p (x + C.J x) = _ + _
  rw [map_add, C.comm_limit]

theorem lim_zero_iff : C.lim p = 0 ↔ ultrafilterOperator U p = 0 := by
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro x
    change ultrafilterOperator U p x = 0
    apply C.sym_eq_zero
    · rw [← C.sym_lim, he, zero_apply]
    · rw [← map_smul, ← C.sym_lim, he, zero_apply]
  · intro he
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ultrafilterOperator U p x = 0
    rw [he, zero_apply]

theorem mild_iff [Countable G] : IsMildlyMixing U ↔
    ∀ p ∈ freeUltrafilters G, ∀ v : C.real, v ≠ 0 → ‖C.lim p v‖ < ‖v‖ := by
  constructor
  · intro hm p hp x hx
    exact LightMixing.strict_limit_of_mild U hm p hp x.val
      (fun he ↦ hx (Subtype.ext he))
  · rintro h x ⟨g,hg,hx⟩
    obtain ⟨p,hp,he⟩ := exists_freeIdempotent_fixed_of_rigidAlong U g hg x hx
    have hz (y : H) (hy : ultrafilterOperator U p y = y) : C.sym y = 0 := by
      by_contra hn
      have hlt := h p hp.1 _ hn
      rw [C.sym_lim, hy] at hlt
      exact (lt_irrefl _) hlt
    exact C.sym_eq_zero x (hz _ he) (hz _ (by rw [map_smul, he]))

end RealForm

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianProjective -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/














/-! # Gaussian laws with arbitrary index sets

The compactification and projective family arguments generalize
Mixing/SupportingGaussianPath.lean. On the compactified full product use
the Borel σ-algebra. Coordinatewise recovery takes values in the cylinder
σ-algebra, so this step does not need countability of the index set. -/

section

open Function MeasureTheory ProbabilityTheory Set WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace ComplexConjugate

namespace LightMixing.Gaussian

noncomputable section

private theorem measurable_ereal_toReal : Measurable EReal.toReal := by
  classical
  let s : Set EReal := {⊥, ⊤}ᶜ
  have hs : MeasurableSet s := (measurableSet_singleton _ |>.insert _).compl
  have h := EReal.continuousOn_toReal.measurable_piecewise
    (continuousOn_const (c := (0 : ℝ))) hs
  convert h using 1
  funext x
  change x.toReal = s.piecewise EReal.toReal (fun _ ↦ 0) x
  by_cases hx : x ∈ s
  · rw [Set.piecewise_eq_of_mem s _ _ hx]
  · rw [Set.piecewise_eq_of_notMem s _ _ hx]
    have hbad : x = ⊥ ∨ x = ⊤ := by
      simpa only [s, mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] using hx
    rcases hbad with rfl | rfl <;> simp

variable {ι : Type*} [DecidableEq ι]

private def pad (J : Finset ι) (x : J → ℝ) (i : ι) : EReal :=
  if hi : i ∈ J then (x ⟨i, hi⟩ : EReal) else 0

private theorem continuous_pad (J : Finset ι) : Continuous (pad J) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ J
  · simp only [pad, dite_eq_left hi]
    exact continuous_coe_real_ereal.comp (continuous_apply (⟨i, hi⟩ : J))
  · simp [pad, hi]
    exact continuous_const

omit [DecidableEq ι] in
private def compactify (I : Finset ι) (x : I → ℝ) (i : I) : EReal := (x i : EReal)

omit [DecidableEq ι] in
private theorem measurable_compactify (I : Finset ι) : Measurable (compactify I) :=
  Measurable.of_eval fun i ↦ continuous_coe_real_ereal.measurable.comp (measurable_pi_apply i)

omit [DecidableEq ι] in
private theorem continuous_project (I : Finset ι) :
    Continuous (I.restrict (π := fun _ : ι ↦ EReal)) :=
  continuous_pi fun i ↦ continuous_apply (i : ι)

/-- Real projective extension, by compactifying each coordinate and applying the
finite intersection property to the closed conditions prescribing the finite marginals. -/
theorem exists_real_projective_limit (P : (I : Finset ι) → Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι ↦ ℝ) P) :
    ∃ μ : Measure (ι → ℝ), IsProjectiveLimit (α := fun _ : ι ↦ ℝ) μ P := by
  classical
  let : MeasurableSpace (ι → EReal) := borel _
  have : BorelSpace (ι → EReal) := ⟨rfl⟩
  let prob (I : Finset ι) : ProbabilityMeasure (I → ℝ) := ⟨P I, inferInstance⟩
  let fiber (I : Finset ι) : Set (ProbabilityMeasure (ι → EReal)) :=
    {μ | μ.map (I.restrict (π := fun _ ↦ EReal)) = (prob I).map (compactify I)}
  have hclosed (I : Finset ι) : IsClosed (fiber I) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_project I)) continuous_const
  have hfinite (D : Finset (Finset ι)) : (⋂ I ∈ D, fiber I).Nonempty := by
    let J := D.biUnion id
    refine ⟨(prob J).map (pad J), ?_⟩
    simp only [mem_iInter]
    intro I hI
    have hsub : I ⊆ J := Finset.subset_biUnion_of_mem id hI
    change ((prob J).map (pad J)).map (I.restrict (π := fun _ ↦ EReal)) =
      (prob I).map (compactify I)
    apply ProbabilityMeasure.toMeasure_injective
    change ((P J).map (pad J)).map (I.restrict (π := fun _ ↦ EReal)) = (P I).map (compactify I)
    rw [Measure.map_map (continuous_project I).measurable (continuous_pad J).measurable]
    have heq : I.restrict (π := fun _ ↦ EReal) ∘ pad J =
        compactify I ∘ Finset.restrict₂ (π := fun _ ↦ ℝ) hsub := by
      funext x i
      simp [pad, compactify, hsub i.2]
    rw [heq, ← Measure.map_map (measurable_compactify I) (Finset.measurable_restrict₂ hsub),
      ← hP J I hsub]
  obtain ⟨ν, hν⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  let recover (x : ι → EReal) (i : ι) : ℝ := (x i).toReal
  have hrecover : Measurable recover :=
    Measurable.of_eval fun i ↦ measurable_ereal_toReal.comp (continuous_apply i).measurable
  refine ⟨(ν : Measure (ι → EReal)).map recover, ?_⟩
  intro I
  let recoverI (x : I → EReal) (i : I) : ℝ := (x i).toReal
  have hrecoverI : Measurable recoverI :=
    Measurable.of_eval fun i ↦ measurable_ereal_toReal.comp (measurable_pi_apply i)
  have hνI := mem_iInter.mp hν I
  have hνI' := congrArg (fun p : ProbabilityMeasure (I → EReal) ↦ (p : Measure (I → EReal))) hνI
  change (ν : Measure (ι → EReal)).map (I.restrict (π := fun _ ↦ EReal)) =
    (P I).map (compactify I) at hνI'
  rw [Measure.map_map I.measurable_restrict hrecover,
    show I.restrict (π := fun _ ↦ ℝ) ∘ recover =
      recoverI ∘ I.restrict (π := fun _ ↦ EReal) from rfl,
    ← Measure.map_map hrecoverI (continuous_project I).measurable, hνI',
    Measure.map_map hrecoverI (measurable_compactify I)]
  rw [show recoverI ∘ compactify I = id by funext x i; simp [recoverI, compactify], Measure.map_id]

/-- The centered Gaussian law on a finite set of times, in product coordinates. -/
def finiteGaussianFamily (c : ι → ι → ℝ) (I : Finset ι) : Measure (I → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ I)
    (Matrix.of fun i j : I ↦ c i j)).map
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm

instance finiteGaussianFamily_isProbability (c : ι → ι → ℝ) (I : Finset ι) :
    IsProbabilityMeasure (finiteGaussianFamily c I) := by
  unfold finiteGaussianFamily
  infer_instance

private theorem preserving_ofLp (c : ι → ι → ℝ) (I : Finset ι) :
    MeasurePreserving ofLp
      (multivariateGaussian (0 : EuclideanSpace ℝ I)
        (Matrix.of fun i j : I ↦ c i j)) (finiteGaussianFamily c I) where
  measurable := by fun_prop
  map_eq := rfl

theorem preserving_toLp (c : ι → ι → ℝ) (I : Finset ι) :
    MeasurePreserving (toLp 2) (finiteGaussianFamily c I)
      (multivariateGaussian (0 : EuclideanSpace ℝ I)
        (Matrix.of fun i j : I ↦ c i j)) where
  measurable := by fun_prop
  map_eq := by
    rw [finiteGaussianFamily, Measure.map_map]
    · simp [← MeasurableEquiv.coe_toLp]
    all_goals fun_prop

theorem finiteGaussianFamily_projective (c : ι → ι → ℝ)
    (hc : ∀ I : Finset ι, (Matrix.of fun i j : I ↦ c i j).PosSemidef) :
    IsProjectiveMeasureFamily (α := fun _ : ι ↦ ℝ) (finiteGaussianFamily c) := by
  intro I J hJI
  nth_rw 2 [finiteGaussianFamily]
  rw [Measure.map_map]
  · have h : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        ofLp ∘ EuclideanSpace.restrict₂ hJI := by ext; simp
    rw [h]
    symm
    have hr := measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
      (hc I) hJI
    change MeasurePreserving _ _ (multivariateGaussian (0 : EuclideanSpace ℝ J)
      (Matrix.of fun i j : J ↦ c i j)) at hr
    exact ((preserving_ofLp c J).comp hr).map_eq
  · exact Finset.measurable_restrict₂ _
  · fun_prop


end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianExistence -/

/-! # Existence of isonormal processes and of fields with a prescribed covariance -/

section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : V → V → ℝ}

/-- A positive semidefinite symmetric bilinear form. -/
structure IsKernel (K : V → V → ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  pos : ∀ x, 0 ≤ K x x
  add : ∀ x y z, K (x + y) z = K x z + K y z
  smul : ∀ (t : ℝ) x y, K (t • x) y = t * K x y

theorem IsKernel.sum (h : IsKernel K) {I : Type*} [Fintype I]
    (v : I → V) (w : V) : K (∑ i, v i) w = ∑ i, K (v i) w := by
  let ℓ : V →ₗ[ℝ] ℝ := {
    toFun := fun x ↦ K x w
    map_add' := fun x y ↦ h.add x y w
    map_smul' := fun c x ↦ h.smul c x w }
  exact map_sum ℓ _ _

theorem IsKernel.psd (h : IsKernel K) (I : Finset V) :
    (Matrix.of fun i j : I ↦ K i j).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.ext (fun i j ↦ h.symm j i)
  intro a
  let x := ∑ i : I, a i • (i : V)
  have he : K x x = ∑ i : I, ∑ j : I, a i * (K i j * a j) := by
    unfold x
    rw [h.sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.smul, h.symm, h.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h.smul, h.symm (j : V), mul_comm (a j)]
  have hn := h.pos x
  rw [he] at hn
  simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum] using hn

variable {μ : Measure (Path V)}

omit [AddCommGroup V] [Module ℝ V] in
theorem finite_preserving [DecidableEq V]
    (hp : IsProjectiveLimit (α := fun _ : V ↦ ℝ) μ (finiteGaussianFamily K)) (I : Finset V) :
    MeasurePreserving (fun x ↦ WithLp.toLp 2 (I.restrict x)) μ
      (multivariateGaussian (0 : EuclideanSpace ℝ I)
        (Matrix.of fun i j : I ↦ K i j)) :=
  (preserving_toLp K I).comp ⟨I.measurable_restrict, hp I⟩

theorem IsKernel.marginal (h : IsKernel K) [DecidableEq V]
    (hp : IsProjectiveLimit (α := fun _ : V ↦ ℝ) μ (finiteGaussianFamily K)) (v : V) :
    MeasurePreserving (coord v) μ (gaussianReal 0 (K v v).toNNReal) := by
  let I : Finset V := {v}
  let i : I := ⟨v, by simp [I]⟩
  exact (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (i := i) (h.psd I)).comp (finite_preserving hp I)

theorem IsKernel.cov (h : IsKernel K) [DecidableEq V]
    (hp : IsProjectiveLimit (α := fun _ : V ↦ ℝ) μ (finiteGaussianFamily K)) (v w : V) :
    cov[coord v, coord w; μ] = K v w := by
  let I : Finset V := {v,w}
  let i : I := ⟨v, by simp [I]⟩
  let j : I := ⟨w, by simp [I]⟩
  have he := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (h.psd I) i j
  have hf := finite_preserving hp I
  rw [← hf.map_eq, covariance_map_fun (by fun_prop) (by fun_prop) hf.measurable.aemeasurable] at he
  exact he

theorem IsKernel.linear (h : IsKernel K) [DecidableEq V]
    (hp : IsProjectiveLimit (α := fun _ : V ↦ ℝ) μ (finiteGaussianFamily K)) :
    LinearField μ coord := by
  have hm (v : V) : MemLp (coord v) 2 μ := by
    have hi : HasGaussianLaw (coord v) μ :=
      HasLaw.hasGaussianLaw (μ := gaussianReal 0 (K v v).toNNReal)
        ⟨(h.marginal hp v).measurable.aemeasurable, (h.marginal hp v).map_eq⟩
    exact hi.memLp_two
  have hc (v : V) : (∫ x, coord v x ∂μ) = 0 := by
    have he := integral_id_gaussianReal (μ := 0) (v := (K v v).toNNReal)
    rw [← (h.marginal hp v).map_eq, integral_map (f := fun x : ℝ ↦ x)
      (h.marginal hp v).measurable.aemeasurable
      measurable_id.aestronglyMeasurable] at he
    exact he
  let Y (v : V) := (hm v).toLp (coord v)
  have hY (v w : V) : ⟪Y v, Y w⟫_ℝ = K v w := by
    rw [L2.inner_def, ← h.cov hp v w, covariance, hc, hc]
    apply integral_congr_ae
    filter_upwards [(hm v).coeFn_toLp, (hm w).coeFn_toLp] with x hv hw
    simp only [Y, hv, hw, sub_zero, Real.inner_apply]
  refine ⟨fun v ↦ measurable_pi_apply v, ?_, ?_⟩
  · intro u v
    change coord (u + v) =ᵐ[μ] (coord u + coord v)
    rw [← MemLp.toLp_eq_toLp_iff (hm (u+v)) ((hm u).add (hm v)), MemLp.toLp_add]
    change Y (u + v) = Y u + Y v
    have hz (w : V) : ⟪Y (u+v) - (Y u + Y v), Y w⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, hY, hY, hY, h.add, sub_self]
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ, inner_sub_right, inner_add_right, hz, hz, hz]
    simp
  · intro c v
    change coord (c • v) =ᵐ[μ] (c • coord v)
    rw [← MemLp.toLp_eq_toLp_iff (hm (c • v)) ((hm v).const_smul c), MemLp.toLp_const_smul]
    change Y (c • v) = c • Y v
    have hz (w : V) : ⟪Y (c • v) - c • Y v, Y w⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, hY, hY, h.smul, sub_self]
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ, inner_sub_right, real_inner_smul_right, hz, hz]
    simp

theorem IsKernel.exists_field (h : IsKernel K) :
    ∃ μ : Measure (Path V), IsProbabilityMeasure μ ∧
      FieldLaw μ coord (fun v ↦ K v v / 2) := by
  classical
  obtain ⟨μ, hp⟩ := exists_real_projective_limit (finiteGaussianFamily K)
    (finiteGaussianFamily_projective K h.psd)
  refine ⟨μ, hp.isProbabilityMeasure, h.linear hp, ?_⟩
  intro v
  have hm := h.marginal hp v
  have he := mgf_gaussianReal
    (show HasLaw (coord v) (gaussianReal 0 (K v v).toNNReal) μ from
      ⟨hm.measurable.aemeasurable, hm.map_eq⟩) 1
  simpa [mgf, Real.coe_toNNReal _ (h.pos v)] using he

theorem exists_isonormal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ γ : Measure (Path E), IsProbabilityMeasure γ ∧ Isonormal γ := by
  have hk : IsKernel (fun x y : E ↦ ⟪x,y⟫_ℝ) := {
    symm := fun x y ↦ real_inner_comm y x
    pos := fun _ ↦ real_inner_self_nonneg
    add := fun _ _ _ ↦ inner_add_left _ _ _
    smul := fun _ _ _ ↦ real_inner_smul_left _ _ _ }
  simpa only [Isonormal, real_inner_self_eq_norm_sq] using hk.exists_field

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianCoupling -/

/-! # Gaussian coupling of a contraction -/

section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {γ : Measure (Path E)} [IsFiniteMeasure γ]

theorem FieldLaw.coord_map {μ : Measure (Path V)} [IsFiniteMeasure μ] {Q : V → ℝ}
    (h : FieldLaw μ coord Q) (hg : Isonormal γ) (L : E →ₗ[ℝ] V)
    (hl : ∀ x, Q (L x) = ‖x‖ ^ 2 / 2) :
    MeasurePreserving (fun ω v ↦ ω (L v)) μ γ := by
  have ht : LinearField μ (fun v ↦ coord (L v)) := {
    meas := fun v ↦ h.meas _
    add := fun u v ↦ by rw [map_add]; exact h.add _ _
    smul := fun t v ↦ by rw [map_smul]; exact h.smul _ _ }
  refine ⟨Measurable.of_eval (fun v ↦ measurable_pi_apply _), ?_⟩
  have he := law_eq_of_exp ht hg.toLinearField
    (fun v ↦ by rw [h.laplace]; exact Real.exp_pos _)
    (fun v ↦ by rw [h.laplace, hl, FieldLaw.laplace hg]) id
  change μ.map (fun ω v ↦ ω (L v)) = γ.map id at he
  rwa [Measure.map_id] at he

def jointKernel (P : E →L[ℝ] E) (v w : E × E) :=
  ⟪v.1,w.1⟫_ℝ + ⟪v.2,w.2⟫_ℝ + ⟪v.1,P w.2⟫_ℝ + ⟪P v.2,w.1⟫_ℝ

theorem joint_diag (P : E →L[ℝ] E) (v : E × E) :
    jointKernel P v v / 2 = quadratic P v := by
  rw [jointKernel, quadratic, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (P v.2)]
  ring

theorem kernel_of_contraction {P : E →L[ℝ] E} (hP : ∀ v, ‖P v‖ ≤ ‖v‖) :
    IsKernel (jointKernel P) where
  symm v w := by
    simp only [jointKernel]
    rw [real_inner_comm w.1 v.1, real_inner_comm w.2 v.2, real_inner_comm w.1 (P v.2),
      real_inner_comm (P w.2) v.1]
    ring
  pos v := by
    have hn : 0 ≤ ‖v.1 + P v.2‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hn
    have hd := joint_diag P v
    rw [quadratic] at hd
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hP v.2) 2]
  add v w z := by
    simp only [jointKernel, Prod.fst_add, Prod.snd_add, map_add, inner_add_left]
    ring
  smul t v w := by
    simp only [jointKernel, Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_left]
    ring

def split (ω : Path (E × E)) : Path E × Path E :=
  (fun v ↦ ω (v, 0), fun w ↦ ω (0, w))

omit [InnerProductSpace ℝ E] in
theorem split_meas : Measurable (split (E := E)) :=
  (Measurable.of_eval fun i ↦ measurable_pi_apply (i, (0 : E))).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply ((0 : E), i))

/-- Every contraction has a Gaussian joining with the desired covariance. -/
theorem exists_coupling (hg : Isonormal γ) {P : E →L[ℝ] E} (hP : ∀ v, ‖P v‖ ≤ ‖v‖) :
    ∃ q : Measure (Path E × Path E), IsProbabilityMeasure q ∧ Coupling P γ q := by
  obtain ⟨μ, hμ, h⟩ := (kernel_of_contraction hP).exists_field
  simp only [joint_diag] at h
  refine ⟨μ.map split, (Measure.isProbabilityMeasure_map_iff split_meas.aemeasurable).mpr hμ,
    ?_, ?_, ?_⟩
  · refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst split_meas]
    exact (h.coord_map hg (LinearMap.inl ℝ E E) (by simp [quadratic])).map_eq
  · refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd split_meas]
    exact (h.coord_map hg (LinearMap.inr ℝ E E) (by simp [quadratic])).map_eq
  intro v w
  rw [integral_map split_meas.aemeasurable (by fun_prop), ← h.laplace]
  apply integral_congr_ae
  filter_upwards [h.add (v, 0) (0, w)] with ω he
  simpa [split, coord] using congrArg Real.exp he.symm

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianTotal -/

/-! # Totality of the exponential vectors -/

section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsProbabilityMeasure γ] in
theorem laplace_weighted (f : Path E → ℝ) (hm : Measurable f) (hf : ∀ x, 0 ≤ f x)
    (v : E) :
    (∫ x, Real.exp (coord v x) ∂γ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
    ∫ x, f x * Real.exp (coord v x) ∂γ := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf _), smul_eq_mul]

theorem Isonormal.orthogonal_zero (hg : Isonormal γ) (f : Lp ℝ 2 γ)
    (he : ∀ v, ⟪f, vector hg v⟫_ℝ = 0) : f = 0 := by
  let u (x : Path E) := 1 + |f x|
  let w (x : Path E) := u x + f x
  have mf : Measurable (f : Path E → ℝ) := (Lp.stronglyMeasurable f).measurable
  have mu : Measurable u := measurable_const.add (show Measurable (fun x ↦ |f x|) by
    simpa only [Real.norm_eq_abs] using mf.norm)
  have mw : Measurable w := mu.add mf
  have hu (x : Path E) : 0 < u x := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  have hw (x : Path E) : 0 ≤ w x := by
    unfold w u
    linarith [neg_le_abs (f x)]
  have hf : Integrable (f : Path E → ℝ) γ := (Lp.memLp f).integrable (by norm_num)
  have iu : Integrable u γ := (integrable_const _).add hf.abs
  have iw : Integrable w γ := iu.add hf
  let ρ := γ.withDensity (fun x ↦ ENNReal.ofReal (u x))
  let ν := γ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal iu.2
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal iw.2
  have iu' (v : E) : Integrable (fun x ↦ u x * Real.exp (coord v x)) γ := by
    have ie := FieldLaw.exp_int hg v
    have hm : Integrable (fun x ↦ |f x| * Real.exp (coord v x)) γ := by
      have ha := ((Lp.memLp f).integrable_mul (vector_memLp hg v)).abs
      have ha' := ha.mul_const (Real.exp (‖v‖^2 / 2))
      apply ha'.congr
      filter_upwards with x
      change |f x * Real.exp (coord v x - ‖v‖^2 / 2)| * _ = _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_sub]
      field_simp
    convert ie.add hm using 1
    funext x
    simp only [u, add_mul, one_mul, Pi.add_apply]
  have hzero (v : E) : (∫ x, f x * Real.exp (coord v x) ∂γ) = 0 := by
    have h := he v
    rw [L2.inner_def] at h
    calc
      _ = (∫ x, ⟪f x, vector hg v x⟫_ℝ ∂γ) * Real.exp (‖v‖^2 / 2) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [vector_ae hg v] with x hx
        rw [hx, Real.inner_apply, normalizedExp, Real.exp_sub]
        field_simp
      _ = 0 := by rw [h, zero_mul]
  have hp (v : E) : 0 < ∫ x, Real.exp (coord v x) ∂ρ := by
    rw [show ρ = _ from rfl, laplace_weighted u mu (fun x ↦ (hu x).le)]
    refine (Real.exp_pos (‖v‖^2 / 2)).trans_le ?_
    rw [← FieldLaw.laplace hg]
    exact integral_mono (FieldLaw.exp_int hg v) (iu' v) (fun x ↦
      le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _)))
  have hEq (v : E) : (∫ x, Real.exp (coord v x) ∂ρ) = ∫ x, Real.exp (coord v x) ∂ν := by
    have hi : Integrable (fun x ↦ f x * Real.exp (coord v x)) γ := by
      have ha := ((Lp.memLp f).integrable_mul (vector_memLp hg v)).mul_const
        (Real.exp (‖v‖^2 / 2))
      apply ha.congr
      filter_upwards with x
      change f x * Real.exp (coord v x - ‖v‖^2 / 2) * _ = _
      rw [Real.exp_sub]
      field_simp
    unfold ρ ν
    rw [laplace_weighted u mu (fun x ↦ (hu x).le), laplace_weighted w mw hw]
    simp only [w, add_mul, integral_add (iu' v) hi, hzero, add_zero]
  have hr : ρ ≪ γ := withDensity_absolutelyContinuous _ _
  have hn : ν ≪ γ := withDensity_absolutelyContinuous _ _
  have ht := law_eq_of_exp (hg.toLinearField.ac hr) (hg.toLinearField.ac hn) hp hEq id
  change ρ.map id = ν.map id at ht
  rw [Measure.map_id, Measure.map_id] at ht
  have ha := (withDensity_eq_iff_of_sigmaFinite mu.ennreal_ofReal.aemeasurable
    mw.ennreal_ofReal.aemeasurable).mp ht
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℝ 2 γ] with x hx hz
  have hc := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (hu x).le, ENNReal.toReal_ofReal (hw x)] at hc
  unfold w at hc
  rw [hz]
  exact (left_eq_add.mp hc)

theorem Isonormal.total (hg : Isonormal γ) :
    Dense (↑(Submodule.span ℝ (range (vector hg))) : Set (Lp ℝ 2 γ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro f hf
  exact hg.orthogonal_zero f fun v ↦ Submodule.inner_left_of_mem_orthogonal
    (Submodule.subset_span (mem_range_self v)) hf

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianOperator -/

/-! # Gaussian operators as adjoints of pullbacks -/

section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} {q : Measure (Path E × Path E)} {P : E →L[ℝ] E}

namespace Coupling

def first (hq : Coupling P γ q) : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 q :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hq.fst).toContinuousLinearMap

def second (hq : Coupling P γ q) : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 q :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hq.snd).toContinuousLinearMap

/-- Second quantization: pull back on the second coordinate and integrate
conditionally over the first. -/
def op (hq : Coupling P γ q) : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ :=
  hq.first.adjoint.comp hq.second

theorem inner_op (hq : Coupling P γ q) (x y : Lp ℝ 2 γ) :
    ⟪x, hq.op y⟫_ℝ = ⟪hq.first x, hq.second y⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem op_bound (hq : Coupling P γ q) : ‖hq.op‖ ≤ 1 := by
  have h1 : ‖hq.first‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact ((Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hq.fst).norm_map x).le
  have h2 : ‖hq.second‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact ((Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hq.snd).norm_map x).le
  exact (hq.first.adjoint.opNorm_comp_le hq.second).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

variable [IsProbabilityMeasure γ]

theorem inner_event [IsFiniteMeasure q] (hq : Coupling P γ q) {A B : Set (Path E)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪indicatorConstLp 2 ha (measure_ne_top γ _) (1 : ℝ),
      hq.op (indicatorConstLp 2 hb (measure_ne_top γ _) (1 : ℝ))⟫_ℝ =
      q.real (A ×ˢ B) := by
  rw [hq.inner_op]
  change ⟪Lp.compMeasurePreserving _ hq.fst (indicatorConstLp 2 ha _ (1 : ℝ)),
    Lp.compMeasurePreserving _ hq.snd (indicatorConstLp 2 hb _ (1 : ℝ))⟫_ℝ = _
  rw [Lp.indicatorConstLp_compMeasurePreserving, Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _

omit [IsProbabilityMeasure γ] in
theorem inner_operator_vector (hq : Coupling P γ q) (hg : Isonormal γ) (u v : E) :
    ⟪vector hg u, hq.op (vector hg v)⟫_ℝ = Real.exp ⟪u,P v⟫_ℝ := by
  have h1 : (hq.first (vector hg u) : Path E × Path E → ℝ) =ᵐ[q]
      normalizedExp coord u ∘ Prod.fst :=
    (Lp.coeFn_compMeasurePreserving _ hq.fst).trans
      (hq.fst.quasiMeasurePreserving.ae (vector_ae hg u))
  have h2 : (hq.second (vector hg v) : Path E × Path E → ℝ) =ᵐ[q]
      normalizedExp coord v ∘ Prod.snd :=
    (Lp.coeFn_compMeasurePreserving _ hq.snd).trans
      (hq.snd.quasiMeasurePreserving.ae (vector_ae hg v))
  rw [hq.inner_op, L2.inner_def]
  calc
    _ = ∫ z, Real.exp (z.1 u + z.2 v) / Real.exp (‖u‖^2 / 2 + ‖v‖^2 / 2) ∂q := by
      apply integral_congr_ae
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2, Real.inner_apply]
      simp only [Function.comp_apply, normalizedExp, coord, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    _ = _ := by
      rw [integral_div, hq.laplace, quadratic, ← Real.exp_sub]
      congr 1
      ring

theorem op_vector (hq : Coupling P γ q) (hg : Isonormal γ) (v : E) :
    hq.op (vector hg v) = vector hg (P v) := by
  apply sub_eq_zero.mp
  apply hg.orthogonal_zero
  intro u
  rw [real_inner_comm, inner_sub_right, hq.inner_operator_vector, inner_vector hg u (P v), sub_self]

theorem op_ext (hg : Isonormal γ) {A B : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ}
    (h : ∀ v, A (vector hg v) = B (vector hg v)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
  suffices A.adjoint y = B.adjoint y by rw [this]
  apply sub_eq_zero.mp
  apply hg.orthogonal_zero
  intro v
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, h, sub_self]

theorem op_mul (hg : Isonormal γ) {Q : E →L[ℝ] E}
    {r s : Measure (Path E × Path E)} (hp : Coupling P γ q) (hq : Coupling Q γ r)
    (hpq : Coupling (P.comp Q) γ s) :
    hp.op.comp hq.op = hpq.op := by
  apply op_ext hg
  intro v
  rw [ContinuousLinearMap.comp_apply, hq.op_vector, hp.op_vector, hpq.op_vector]
  rfl

end Coupling
end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianEvents -/

/-! # Detection of independence and isometric directions by Gaussian events -/

section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace LightMixing.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ]
    {q : Measure (Path E × Path E)} {P : E →L[ℝ] E}

theorem product_coupling (hg : Isonormal γ) :
    Coupling (0 : E →L[ℝ] E) γ (γ.prod γ) where
  fst := measurePreserving_fst
  snd := measurePreserving_snd
  laplace v w := by
    simp only [Real.exp_add]
    change (∫ z, Real.exp (coord v z.1) * Real.exp (coord w z.2) ∂γ.prod γ) = _
    rw [integral_prod_mul (fun x ↦ Real.exp (coord v x)) (fun x ↦ Real.exp (coord w x)),
      FieldLaw.laplace hg, FieldLaw.laplace hg]
    simp [quadratic, Real.exp_add]

theorem Coupling.zero_of_product (hg : Isonormal γ) (hq : Coupling P γ q) (he : q = γ.prod γ) :
    P = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := hq.laplace (P v) v
  rw [he, (product_coupling hg).laplace, Real.exp_eq_exp] at h
  simp only [quadratic, zero_apply, inner_zero_right, add_zero, left_eq_add] at h
  exact inner_self_eq_zero.mp h

theorem Isonormal.positive_half (hg : Isonormal γ) (v : E) (hv : v ≠ 0) :
    0 < γ {x | 0 < x v} := by
  by_contra! hn
  have ha : ∀ᵐ x ∂γ, x v ≤ 0 := by
    rw [ae_iff]
    simpa only [not_le] using nonpos_iff_eq_zero.mp hn
  have hm : (fun x ↦ Real.exp (coord v x)) ≤ᵐ[γ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ha] with x hx
    exact Real.exp_le_one_iff.mpr hx
  have hle := integral_mono_ae (FieldLaw.exp_int hg v) (integrable_const _) hm
  rw [FieldLaw.laplace hg, integral_const, probReal_univ, one_smul, Real.exp_le_one_iff] at hle
  exact (div_pos (pow_pos (norm_pos_iff.mpr hv) 2) (by norm_num : (0 : ℝ) < 2)).not_ge hle

/-- Norm preservation in a direction forces deterministic agreement of the
corresponding first-chaos variables on the two sides. -/
theorem Coupling.agree_of_isometry (hg : Isonormal γ) (hq : Coupling P γ q) (v : E)
    (hv : ‖P v‖ = ‖v‖) : ∀ᵐ z ∂q, z.1 (P v) = z.2 v := by
  let f := vector hg (P v)
  let g := vector hg v
  have hf : ‖hq.first f‖ = ‖f‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hq.fst).norm_map f
  have hγ : ‖hq.second g‖ = ‖g‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hq.snd).norm_map g
  have hfg : hq.first f = hq.second g := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs : ‖hq.first f - hq.second g‖^2 = 0 := by
      rw [norm_sub_sq_real, hf, hγ, ← hq.inner_op, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      unfold f g
      rw [hq.op_vector, inner_vector hg (P v) (P v), inner_vector hg v v,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv]
      ring
    exact sq_eq_zero_iff.mp hs
  have h₁ : (hq.first f : Path E × Path E → ℝ) =ᵐ[q]
      normalizedExp coord (P v) ∘ Prod.fst :=
    (Lp.coeFn_compMeasurePreserving _ hq.fst).trans
      (hq.fst.quasiMeasurePreserving.ae (vector_ae hg (P v)))
  have h₂ : (hq.second g : Path E × Path E → ℝ) =ᵐ[q]
      normalizedExp coord v ∘ Prod.snd :=
    (Lp.coeFn_compMeasurePreserving _ hq.snd).trans
      (hq.snd.quasiMeasurePreserving.ae (vector_ae hg v))
  rw [hfg] at h₁
  filter_upwards [h₁.symm.trans h₂] with z hz
  simpa only [Function.comp_apply, normalizedExp, coord, hv, Real.exp_eq_exp,
    sub_left_inj] using hz

theorem Coupling.zero_rectangle (hg : Isonormal γ) (hq : Coupling P γ q)
    (v : E) (hv : v ≠ 0) (he : ‖P v‖ = ‖v‖) :
    ∃ A B : Set (Path E), MeasurableSet A ∧ MeasurableSet B ∧
      0 < γ A ∧ 0 < γ B ∧ q (A ×ˢ B) = 0 := by
  have hne : P v ≠ 0 := norm_pos_iff.mp (he.symm ▸ norm_pos_iff.mpr hv)
  refine ⟨{x | 0 < x (P v)}, {x | 0 < x (-v)},
    measurableSet_lt measurable_const (measurable_pi_apply _),
    measurableSet_lt measurable_const (measurable_pi_apply _),
    hg.positive_half _ hne, hg.positive_half _ (neg_ne_zero.mpr hv), ?_⟩
  have hn : ∀ᵐ x ∂γ, x (-v) = - x v := by
    simpa [coord] using hg.smul (-1) v
  have ht : ∀ᵐ z ∂q, ¬ (0 < z.1 (P v) ∧ 0 < z.2 (-v)) := by
    filter_upwards [hq.agree_of_isometry hg v he, hq.snd.quasiMeasurePreserving.ae hn] with z hz hz'
    rw [hz, hz']
    exact fun h ↦ (neg_pos.mp h.2).not_ge h.1.le
  change q {a | 0 < a.1 (P v) ∧ 0 < a.2 (-v)} = 0
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp ht

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianWeak -/

/-! # Testing weak operator limits on exponential vectors -/

section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace LightMixing.Gaussian

noncomputable section

variable {I H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak ultralimits of a bounded family of real Hilbert-space vectors. -/
theorem exists_weak_limit (p : Ultrafilter I) (f : I → H) (r : ℝ) (h : ∀ i, ‖f i‖ ≤ r) :
    ∃ z : H, ∀ x : H, Tendsto (fun i ↦ ⟪f i,x⟫_ℝ) (p : Filter I) (𝓝 ⟪z,x⟫_ℝ) := by
  let R := InnerProductSpace.toDual ℝ H
  let K : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) r
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) r)
  let F (i : I) : K := ⟨(R (f i)).toWeakDual, by
    change dist (R (f i)) 0 ≤ r
    rw [dist_zero_right, R.norm_map]
    exact h i⟩
  let Z := (Ultrafilter.extend F p).1
  refine ⟨R.symm (WeakDual.toStrongDual Z), ?_⟩
  intro x
  rw [show ⟪R.symm (WeakDual.toStrongDual Z),x⟫_ℝ = Z x from
    InnerProductSpace.toDual_symm_apply]
  have hx : Continuous (fun t : WeakDual ℝ H ↦ t x) := WeakBilin.eval_continuous _ x
  have hc : Continuous (fun t : K ↦ t.val x) := hx.comp continuous_subtype_val
  exact (hc.tendsto _).comp (Mixing.tendsto_ultrafilterExtend F p)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ]

theorem Isonormal.weak_test (hg : Isonormal γ) (p : Ultrafilter I)
    (f : I → Lp ℝ 2 γ) (z : Lp ℝ 2 γ) (r : ℝ) (hb : ∀ i, ‖f i‖ ≤ r)
    (ht : ∀ v, Tendsto (fun i ↦ ⟪f i, vector hg v⟫_ℝ) (p : Filter I)
      (𝓝 ⟪z, vector hg v⟫_ℝ)) :
    ∀ x : Lp ℝ 2 γ, Tendsto (fun i ↦ ⟪f i,x⟫_ℝ) (p : Filter I) (𝓝 ⟪z,x⟫_ℝ) := by
  obtain ⟨w, hw⟩ := exists_weak_limit p f r hb
  have he : w = z := by
    apply sub_eq_zero.mp
    apply hg.orthogonal_zero
    intro v
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (tendsto_nhds_unique (hw _) (ht _))
  rwa [← he]

/-- Bounded operators converge weakly when their matrix coefficients converge
on pairs of coherent vectors. -/
theorem Isonormal.wot_test (hg : Isonormal γ) (p : Ultrafilter I)
    (T : I → Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ) (S : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ)
    (hb : ∀ i, ‖T i‖ ≤ 1)
    (ht : ∀ v w, Tendsto (fun i ↦ ⟪vector hg v, T i (vector hg w)⟫_ℝ) (p : Filter I)
      (𝓝 ⟪vector hg v, S (vector hg w)⟫_ℝ)) :
    ∀ x y : Lp ℝ 2 γ, Tendsto (fun i ↦ ⟪x,T i y⟫_ℝ) (p : Filter I)
      (𝓝 ⟪x,S y⟫_ℝ) := by
  have h₁ (v : E) (y : Lp ℝ 2 γ) :
      Tendsto (fun i ↦ ⟪vector hg v,T i y⟫_ℝ) (p : Filter I) (𝓝 ⟪vector hg v,S y⟫_ℝ) := by
    have hbound (i : I) : ‖(T i).adjoint (vector hg v)‖ ≤ ‖vector hg v‖ := by
      have ha : ‖(T i).adjoint‖ ≤ 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact hb i
      simpa using (T i).adjoint.le_of_opNorm_le ha (vector hg v)
    have htest (w : E) :
        Tendsto (fun i ↦ ⟪(T i).adjoint (vector hg v), vector hg w⟫_ℝ) (p : Filter I)
          (𝓝 ⟪S.adjoint (vector hg v), vector hg w⟫_ℝ) := by
      simp only [ContinuousLinearMap.adjoint_inner_left]
      exact ht v w
    simpa only [ContinuousLinearMap.adjoint_inner_left] using
      hg.weak_test p _ _ _ hbound htest y
  intro x y
  have hbound (i : I) : ‖T i y‖ ≤ ‖y‖ := by simpa using (T i).le_of_opNorm_le (hb i) y
  have htest (v : E) :
      Tendsto (fun i ↦ ⟪T i y, vector hg v⟫_ℝ) (p : Filter I)
        (𝓝 ⟪S y, vector hg v⟫_ℝ) := by
    simp_rw [real_inner_comm (vector hg v)]
    exact h₁ v y
  simp_rw [real_inner_comm _ x]
  exact hg.weak_test p _ _ _ hbound htest x

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianSystem -/

/-! # The Gaussian action and its ultrafilter correlations -/

section

open MeasureTheory Filter Set Mixing
open scoped InnerProductSpace Topology

namespace LightMixing.Gaussian

noncomputable section

variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ] (hg : Isonormal γ)
    (U : G →* (E ≃ₗᵢ[ℝ] E))

/-- The canonical Gaussian path action. The representation equations hold
pointwise on paths, and the laws of all coordinates are preserved. -/
def action : Mixing.System G (Path E) where
  measure := γ
  probability := inferInstance
  act g x := fun v ↦ x (U g v)
  act_one := by
    ext x v
    simp
  act_mul g h := by
    ext x v
    rw [mul_comm, map_mul]
    rfl
  preserves g := FieldLaw.coord_map hg hg (U g).toLinearEquiv.toLinearMap (by simp)

def koop (g : G) : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ :=
  (Lp.compMeasurePreservingₗᵢ ℝ ((action hg U).act g)
    ((action hg U).preserves g)).toContinuousLinearMap

theorem koop_bound (g : G) : ‖koop hg U g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ ((action hg U).act g)
    ((action hg U).preserves g)).norm_map x).le

theorem koop_vector (g : G) (v : E) : koop hg U g (vector hg v) = vector hg (U g v) := by
  have hm : MeasurePreserving ((action hg U).act g) γ γ := (action hg U).preserves g
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (vector hg v) hm).trans ?_
  filter_upwards [hm.quasiMeasurePreserving.ae (vector_ae hg v),
    vector_ae hg (U g v)] with x hx hx'
  rw [Function.comp_apply, hx, hx']
  simp [normalizedExp, coord, action]

variable {P : E →L[ℝ] E} {q : Measure (Path E × Path E)} (p : Ultrafilter G)
    (ht : ∀ v w, Tendsto (fun g ↦ ⟪v,U g w⟫_ℝ) (p : Filter G) (𝓝 ⟪v,P w⟫_ℝ))

include ht in
theorem limit_bound (v : E) : ‖P v‖ ≤ ‖v‖ := by
  have hle : ⟪P v,P v⟫_ℝ ≤ ‖P v‖ * ‖v‖ := by
    apply le_of_tendsto (ht (P v) v)
    filter_upwards with g
    simpa using real_inner_le_norm (P v) (U g v)
  rw [real_inner_self_eq_norm_mul_norm] at hle
  by_contra! hn
  exact (mul_lt_mul_of_pos_left hn ((norm_nonneg v).trans_lt hn)).not_ge hle

include ht in
theorem limit_koop (hq : Coupling P γ q) (x y : Lp ℝ 2 γ) :
    Tendsto (fun g ↦ ⟪x, koop hg U g y⟫_ℝ) (p : Filter G) (𝓝 ⟪x, hq.op y⟫_ℝ) := by
  refine hg.wot_test p (koop hg U) hq.op (koop_bound hg U) ?_ x y
  intro v w
  rw [hq.inner_operator_vector]
  convert (Real.continuous_exp.tendsto _).comp (ht v w) using 1
  funext g
  rw [koop_vector, inner_vector hg v (U g w)]
  rfl

include ht in
theorem limit_event [IsFiniteMeasure q] (hq : Coupling P γ q)
    {A B : Set (Path E)} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun g ↦ γ.real (A ∩ (action hg U).act g ⁻¹' B)) (p : Filter G)
      (𝓝 (q.real (A ×ˢ B))) := by
  have h := limit_koop hg U p ht hq (indicatorConstLp 2 ha (measure_ne_top γ _) 1)
    (indicatorConstLp 2 hb (measure_ne_top γ _) 1)
  rw [hq.inner_event] at h
  refine h.congr ?_
  intro g
  have hm : MeasurePreserving ((action hg U).act g) γ γ := (action hg U).preserves g
  change ⟪indicatorConstLp 2 ha _ (1 : ℝ),
    Lp.compMeasurePreserving _ hm
      (indicatorConstLp 2 hb _ (1 : ℝ))⟫_ℝ = _
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianReplacement -/

/-! # Mixing and light mixing of the Gaussian replacement -/

section

open MeasureTheory Filter Set Mixing
open scoped InnerProductSpace Topology

namespace LightMixing.Gaussian

noncomputable section

variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ] (hg : Isonormal γ)
    (U : G →* (E ≃ₗᵢ[ℝ] E)) {P : E →L[ℝ] E} (p : Ultrafilter G)
    (ht : ∀ v w, Tendsto (fun g ↦ ⟪v,U g w⟫_ℝ) (p : Filter G) (𝓝 ⟪v,P w⟫_ℝ))

include ht in
theorem mixing_iff_zero : (action hg U).IsUMixing {p} ↔ P = 0 := by
  rw [Mixing.System.isUMixing_iff_events]
  constructor
  · intro hm
    obtain ⟨q, hq, hqq⟩ := exists_coupling hg (limit_bound U p ht)
    apply hqq.zero_of_product hg
    apply Measure.ext_prod
    intro A B ha hb
    rw [← measureReal_eq_measureReal_iff, measureReal_prod_prod]
    exact tendsto_nhds_unique (limit_event hg U p ht hqq ha hb)
      (hm p rfl A B ha hb)
  · rintro rfl r hr A B ha hb
    have heq : r = p := hr
    subst r
    have he := limit_event hg U p ht (product_coupling hg) ha hb
    rw [measureReal_prod_prod] at he
    exact he

include ht in
theorem light_iff_strict [CompleteSpace E] :
    (action hg U).IsLightlyMixingAlong p ↔ ∀ v : E, v ≠ 0 → ‖P v‖ < ‖v‖ := by
  obtain ⟨q, hq, hqq⟩ := exists_coupling hg (limit_bound U p ht)
  constructor
  · intro hl v hv
    by_contra! hle
    obtain ⟨A, B, ha, hb, hA, hB, hz⟩ :=
      hqq.zero_rectangle hg v hv ((limit_bound U p ht v).antisymm hle)
    obtain ⟨c, hc, he⟩ := hl A B ha hb hA hB
    have hlim := limit_event hg U p ht hqq ha hb
    have hzero : q.real (A ×ˢ B) = 0 := by rw [Measure.real, hz, ENNReal.toReal_zero]
    exact hc.not_ge ((ge_of_tendsto hlim he).trans_eq hzero)
  · intro hs A B ha hb hA hB
    have hpos : 0 < q.real (A ×ˢ B) :=
      ENNReal.toReal_pos (LightMixing.lemma3_1 hs hg hqq ha hb hA hB).ne' (measure_ne_top _ _)
    obtain ⟨c, hc, hc'⟩ := exists_between hpos
    exact ⟨c, hc, (limit_event hg U p ht hqq ha hb).eventually (le_mem_nhds hc')⟩

end
end LightMixing.Gaussian
end

/-! ## LightMixing.GaussianKoopman -/

/-! # The real centered Koopman representation and its Gaussian replacement -/

section

open MeasureTheory Filter Set Mixing
open scoped InnerProductSpace Topology ComplexConjugate

namespace LightMixing.Gaussian

noncomputable section

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : Mixing.System G X)

def conjZero (f : meanZero S.measure) : meanZero S.measure := by
  refine ⟨star f.val, (mem_meanZero_iff_integral _ _).mpr ?_⟩
  calc
    _ = ∫ x, conj (f.val x) ∂S.measure := integral_congr_ae (Lp.coeFn_star _)
    _ = 0 := by rw [integral_conj, (mem_meanZero_iff_integral _ _).mp f.property, map_zero]

/-- Restrict the centered Koopman representation to the real-valued functions. -/
def koopmanReal : RealForm S.koopmanZeroRep where
  J := conjZero S
  inv f := Subtype.ext (star_star f.val)
  inner u v := by
    change ⟪star u.val, star v.val⟫_ℂ = conj ⟪u.val, v.val⟫_ℂ
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u.val, Lp.coeFn_star v.val] with x hx hy
    rw [hx, hy]
    change ⟪conj (u.val x), conj (v.val x)⟫_ℂ = _
    simp only [RCLike.inner_apply', map_mul]
  comm g u := by
    apply Subtype.ext
    apply Lp.ext
    change (star (Lp.compMeasurePreserving _ (S.preserves g) u.val) : Lp ℂ 2 S.measure) =ᵐ[S.measure]
      Lp.compMeasurePreserving _ (S.preserves g) (star u.val)
    filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving _ (S.preserves g) u.val),
      Lp.coeFn_compMeasurePreserving u.val (S.preserves g),
      Lp.coeFn_compMeasurePreserving (star u.val) (S.preserves g),
      (S.preserves g).quasiMeasurePreserving.ae (Lp.coeFn_star u.val)] with x hs hx hy hstar
    rw [hs, hy]
    simp only [Pi.star_apply, Function.comp_apply, hx, hstar]

variable {γ : Measure (Path (koopmanReal S).real)} [IsProbabilityMeasure γ] (hg : Isonormal γ)

/-- Theorem 3.3, first assertion. The two systems have exactly the same
individual and family mixing ultrafilters. -/
theorem replacement_mixing (F : Set (Ultrafilter G)) :
    (action hg (koopmanReal S).rep).IsUMixing F ↔ S.IsUMixing F := by
  have hp (p : Ultrafilter G) : (action hg (koopmanReal S).rep).IsUMixing {p} ↔
      ultrafilterOperator S.koopmanZeroRep p = 0 :=
    (mixing_iff_zero hg _ p ((koopmanReal S).limit_coeff p)).trans
      ((koopmanReal S).lim_zero_iff p)
  constructor
  · intro h p hmem
    apply (hp p).mp
    rintro t ht
    obtain rfl : t = p := ht
    exact h _ hmem
  · intro h p hmem
    exact (hp p).mpr (h p hmem) p rfl

/-- Theorem 3.3, second assertion. -/
theorem replacement_light [Countable G] :
    (action hg (koopmanReal S).rep).IsLightlyMixing ↔ IsMildlyMixing S.koopmanZeroRep := by
  rw [Mixing.System.isLightlyMixing_iff_free, (koopmanReal S).mild_iff]
  exact forall_congr' fun p ↦ forall_congr' fun _ ↦
    light_iff_strict hg _ p ((koopmanReal S).limit_coeff p)

end
end LightMixing.Gaussian

namespace LightMixing

open Gaussian

/-- Theorem 3.3, including existence of the required Gaussian probability law
on the cylinder σ-algebra of the full Hilbert-indexed path space. -/
theorem theorem3_3 {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X]
    (S : Mixing.System G X) :
    ∃ γ : Measure (Gaussian.Path (koopmanReal S).real), ∃ _ : IsProbabilityMeasure γ,
      ∃ hg : Isonormal γ,
      (∀ F : Set (Ultrafilter G), (action hg (koopmanReal S).rep).IsUMixing F ↔ S.IsUMixing F) ∧
      ((action hg (koopmanReal S).rep).IsLightlyMixing ↔ IsMildlyMixing S.koopmanZeroRep) := by
  obtain ⟨γ,hγ,hg⟩ := exists_isonormal (koopmanReal S).real
  exact ⟨γ,hγ,hg,replacement_mixing S hg, replacement_light S hg⟩

end LightMixing
end

/-! ## LightMixing.GaussianStandard -/

/-! # A countable-coordinate standard Borel model of the Gaussian action

A dense sequence of Hilbert vectors and its translates suffice. Continuity
and totality of the exponential vectors imply that every measurable event
upstairs can be recovered from this countable list, modulo null sets.
-/

section

open MeasureTheory Filter Set Mixing TopologicalSpace
open scoped InnerProductSpace Topology

namespace LightMixing.Gaussian

noncomputable section

variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Measure (Path E)} [IsProbabilityMeasure γ] (hg : Isonormal γ)
    (U : G →* (E ≃ₗᵢ[ℝ] E)) (d : ℕ → E)

def observe (x : Path E) (i : G × ℕ) := x (U i.1 (d i.2))

theorem observe_meas : Measurable (observe U d) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (U i.1 (d i.2))

def translate (g : G) (x : G × ℕ → ℝ) (i : G × ℕ) := x (i.1 * g, i.2)

theorem observe_equiv (g : G) :
    observe U d ∘ (action hg U).act g = translate g ∘ observe U d := by
  funext x i
  change x (U g (U i.1 (d i.2))) = x (U (i.1 * g) (d i.2))
  rw [mul_comm i.1 g, map_mul]
  rfl

def standardAction : Mixing.System G (G × ℕ → ℝ) where
  measure := γ.map (observe U d)
  probability := (Measure.isProbabilityMeasure_map_iff (observe_meas U d).aemeasurable).mpr
    inferInstance
  act := translate
  act_one := by funext y i; simp [translate]
  act_mul g h := by funext y i; simp [translate, mul_assoc]
  preserves g := by
    have hm : Measurable (translate g) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have ha : MeasurePreserving ((action hg U).act g) γ γ := (action hg U).preserves g
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm (observe_meas U d), ← observe_equiv hg U d g,
      ← Measure.map_map (observe_meas U d) ha.measurable, ha.map_eq]

def standardFactor : FactorMap (action hg U) (standardAction hg U d) :=
  ⟨observe U d, ⟨observe_meas U d, rfl⟩, observe_equiv hg U d⟩

def pull : Lp ℝ 2 (standardAction hg U d).measure →ₗᵢ[ℝ] Lp ℝ 2 γ :=
  Lp.compMeasurePreservingₗᵢ ℝ (observe U d) (standardFactor hg U d).preserves

theorem vector_range (n : ℕ) : vector hg (d n) ∈ range (pull hg U d) := by
  let f (y : G × ℕ → ℝ) := Real.exp (y (1,n) - ‖d n‖^2 / 2)
  have hf : Measurable f := ((measurable_pi_apply (1,n)).sub measurable_const).exp
  have he : f ∘ observe U d = normalizedExp coord (d n) := by
    funext x
    simp [f, observe, normalizedExp, coord]
  have hm : MemLp f 2 (standardAction hg U d).measure := by
    change MemLp f 2 (γ.map (observe U d))
    rw [memLp_map_measure_iff hf.aestronglyMeasurable (observe_meas U d).aemeasurable, he]
    exact vector_memLp hg _
  have hp : MeasurePreserving (observe U d) γ (standardAction hg U d).measure :=
    (standardFactor hg U d).preserves
  refine ⟨hm.toLp f, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ hp).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans
      ((EventuallyEq.of_eq he).trans (vector_ae hg _).symm))

theorem pull_surjective (hd : DenseRange d) : Function.Surjective (pull hg U d) := by
  let R := (pull hg U d).toLinearMap.range
  have hc : IsClosed (R : Set (Lp ℝ 2 γ)) :=
    (pull hg U d).isometry.isClosedEmbedding.isClosed_range
  have hv : range (vector hg) ⊆ (R : Set (Lp ℝ 2 γ)) := by
    rintro _ ⟨v, rfl⟩
    have hsub : range d ⊆ vector hg ⁻¹' (R : Set (Lp ℝ 2 γ)) := by
      rintro _ ⟨n, rfl⟩
      exact vector_range hg U d n
    exact closure_minimal hsub (hc.preimage (continuous_vector hg)) (hd v)
  have hs : Submodule.span ℝ (range (vector hg)) ≤ R := Submodule.span_le.mpr hv
  intro f
  exact closure_minimal (show (↑(Submodule.span ℝ (range (vector hg))) : Set (Lp ℝ 2 γ)) ⊆
    (R : Set (Lp ℝ 2 γ)) from hs) hc (hg.total f)

include hg in
theorem lift_event (hd : DenseRange d) {A : Set (Path E)} (ha : MeasurableSet A) :
    ∃ B : Set (G × ℕ → ℝ), MeasurableSet B ∧ observe U d ⁻¹' B =ᵐ[γ] A := by
  classical
  let e := indicatorConstLp 2 ha (measure_ne_top γ _) (1 : ℝ)
  obtain ⟨f, hf⟩ := pull_surjective hg U d hd e
  have hp : MeasurePreserving (observe U d) γ (standardAction hg U d).measure :=
    (standardFactor hg U d).preserves
  have he : (pull hg U d f : Path E → ℝ) =ᵐ[γ] f ∘ observe U d :=
    Lp.coeFn_compMeasurePreserving f hp
  rw [hf] at he
  have hei : (e : Path E → ℝ) =ᵐ[γ] A.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  refine ⟨{y | f y = 1}, measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
    measurable_const, ?_⟩
  filter_upwards [he.symm.trans hei] with x hx
  change (f (observe U d x) = 1) = (x ∈ A)
  simp only [Function.comp_apply] at hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h]

end
end LightMixing.Gaussian
end
