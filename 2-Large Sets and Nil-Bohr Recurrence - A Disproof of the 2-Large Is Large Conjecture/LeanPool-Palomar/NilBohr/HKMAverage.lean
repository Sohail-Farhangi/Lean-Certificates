module

public import NilBohr.HKMEigen

/-! # Averaging a rank-one operator

For a nonzero vector with continuous orbit, the average of the translates
of the associated rank-one operator is compact, symmetric and nonzero.
Its nonzero eigenspaces are finite-dimensional and invariant.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM.Character

open Module InnerProductSpace ComplexConjugate MeasureTheory
open scoped InnerProductSpace

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasure μ]

private theorem int {F : Type} [NormedAddCommGroup F] {φ : A → F} (h : Continuous φ) :
    Integrable φ μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace φ)

def average (V : A → E) : E →L[ℂ] E := ∫ a, rankOne ℂ (V a) (V a) ∂μ

variable {V : A → E} (hV : Continuous V)

omit [MeasurableSpace A] [BorelSpace A] [CompactSpace A] [CompleteSpace E] in
include hV in
theorem rank_cont : Continuous (fun a => rankOne ℂ (V a) (V a)) :=
  ((rankOne ℂ (E := E) (F := E)).flip.cont.comp hV).clm_apply hV

omit [CompleteSpace E] in
include hV in
theorem average_apply (w : E) :
    average μ V w = ∫ a, ⟪V a,w⟫_ℂ • V a ∂μ := by
  unfold average
  rw [ContinuousLinearMap.integral_apply (int μ (rank_cont hV))]
  rfl

include hV in
theorem average_compact : IsCompactOperator (average μ V) := by
  let K := compactOperator (RingHom.id ℂ) E E
  have : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  have : CompleteSpace K := IsClosed.completeSpace_coe
  let R (a : A) : K :=
    ⟨rankOne ℂ (V a) (V a),
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (V a))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (V a))⟩
  have hR : Continuous R := by
    unfold R
    apply Continuous.subtype_mk
    exact rank_cont hV
  have h := (∫ a, R a ∂μ).property
  have he := ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := K) (Fₗ := E →L[ℂ] E)
    K.subtypeL (int μ hR)
  change average μ V = _ at he
  rw [he]
  exact h

include hV in
theorem average_inner (x y : E) :
    ⟪x,average μ V y⟫_ℂ = ∫ a, ⟪V a,y⟫_ℂ * ⟪x,V a⟫_ℂ ∂μ := by
  rw [average_apply μ hV,← integral_inner (int μ (by fun_prop))]
  simp only [inner_smul_right]

include hV in
theorem average_symm : (average μ V).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪average μ V x,y⟫_ℂ = ⟪x,average μ V y⟫_ℂ
  rw [← inner_conj_symm,average_inner μ hV,average_inner μ hV,← integral_conj]
  simp only [map_mul,inner_conj_symm,mul_comm]

variable [μ.IsOpenPosMeasure]

include hV in
theorem average_ne_zero (a : A) (ha : V a ≠ 0) : average μ V ≠ 0 := by
  have hc : Continuous (fun t => ‖⟪V t,V a⟫_ℂ‖ ^ 2) := by fun_prop
  have hp := integral_pos_of_integrable_nonneg_nonzero (x := a) hc (int μ hc)
    (fun t => sq_nonneg _) (by simp [ha])
  intro h
  have he := average_inner μ hV (V a) (V a)
  simp only [h,zero_apply,inner_zero_left,map_zero,
    ← inner_conj_symm (V a),Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  rw [integral_complex_ofReal] at he
  exact hp.ne' (Complex.ofReal_eq_zero.mp he.symm)

variable [AddCommGroup A] [IsTopologicalAddGroup A]
    [μ.IsAddLeftInvariant] (U : A → E →ₗᵢ[ℂ] E)
    (h0 : ∀ v, U 0 v = v) (ha : ∀ a b v, U (a+b) v = U a (U b v))
    (v : E) (hc : Continuous (fun a => U a v))

omit [μ.IsOpenPosMeasure] in
include ha hc in
theorem average_equivariant (a : A) (w : E) :
    average μ (fun b => U b v) (U a w) = U a (average μ (fun b => U b v) w) := by
  rw [average_apply μ hc, average_apply μ hc,
    ← integral_add_left_eq_self (fun b => ⟪U b v,U a w⟫_ℂ • U b v) a]
  have hint : Integrable (fun b => ⟪U b v,w⟫_ℂ • U b v) μ :=
    int μ ((hc.inner continuous_const).smul hc)
  rw [show U a _ = _ from (U a).toContinuousLinearMap.integral_comp_comm hint |>.symm]
  simp only [ha,LinearIsometry.inner_map_map,LinearIsometry.coe_toContinuousLinearMap,map_smul]

include μ h0 ha hc in
theorem exists_eigenvector (hv : v ≠ 0) :
    ∃ w : E, (∃ a, ⟪U a v,w⟫_ℂ ≠ 0) ∧ ∀ a, ∃ z : ℂ, U a w = z • w := by
  let T := average μ (fun b => U b v)
  have hT : IsCompactOperator T := average_compact μ hc
  have hn : T ≠ 0 := average_ne_zero μ hc 0 (by rw [h0]; exact hv)
  rw [Ne,← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT (average_symm μ hc)] at hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := hn
  let W := End.eigenspace T.toLinearMap z
  have : FiniteDimensional ℂ W := ContinuousLinearMap.finite_dimensional_eigenspace hT z hz'
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (End.hasEigenvalue_iff.mp hz)
  have hw (a : A) (w : E) (h : w ∈ W) : U a w ∈ W := by
    apply End.mem_eigenspace_iff.mpr
    change average μ (fun b => U b v) (U a w) = _
    rw [average_equivariant μ U ha v hc]
    change U a (T.toLinearMap w) = _
    rw [End.mem_eigenspace_iff.mp h,map_smul]
  let R (a : A) : W →ₗᵢ[ℂ] W :=
    { toLinearMap := (U a).toLinearMap.restrict (hw a)
      norm_map' := fun w => (U a).norm_map w }
  obtain ⟨w,hw',he⟩ := isometry_eigen R (fun w => Subtype.ext (h0 w))
    (fun a b w => Subtype.ext (ha a b w))
  refine ⟨w.val,?_,fun a => ⟨_,congrArg Subtype.val (he a).choose_spec⟩⟩
  by_contra! h
  have htw : average μ (fun b => U b v) w.val = z • w.val := End.mem_eigenspace_iff.mp w.property
  rw [average_apply μ hc] at htw
  simp only [h,zero_smul,integral_zero] at htw
  exact hw' (Subtype.ext ((smul_eq_zero.mp htw.symm).resolve_left hz'))

end NilBohr.HKM.Character
