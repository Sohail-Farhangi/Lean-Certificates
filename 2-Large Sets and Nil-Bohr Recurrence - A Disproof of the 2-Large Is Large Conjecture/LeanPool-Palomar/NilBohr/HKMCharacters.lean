module

public import NilBohr.HKMAverage

/-! # Characters separate points of compact metrizable abelian groups

Apply the compact averaging operator to the difference between a
continuous function and its translate by the prescribed point. An
eigenvector pairing nontrivially with one of its translates yields a
continuous character that detects this point.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A]

namespace Character

omit [CompactSpace A] [IsTopologicalAddGroup A] in
private theorem circle_char (ζ : A → ℂ) (hc : Continuous ζ) (h0 : ζ 0 = 1)
    (ha : ∀ a b, ζ (a + b) = ζ a * ζ b) (hn : ∀ a, ‖ζ a‖ = 1)
    (x : A) (hx : ζ x ≠ 1) :
    ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0 := by
  let f : A → Circle := fun a => ⟨ζ a, by change dist (ζ a) 0 = 1; rw [dist_zero_right,hn]⟩
  have hfc : Continuous f := hc.subtype_mk _
  have hf (a b : A) : f (a+b) = f a * f b := by
    apply Circle.ext
    rw [Circle.coe_mul]
    exact ha a b
  have hf0 : f 0 = 1 := Circle.ext h0
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have e0 : e 0 = 1 := by simp [e,AddCircle.homeomorphCircle_apply]
  have ea (s t : UnitAddCircle) : e (s+t) = e s * e t := by
    simp [e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  let χ : A →+ UnitAddCircle :=
    { toFun := fun a => e.symm (f a)
      map_zero' := by apply e.injective; rw [e.apply_symm_apply,hf0,e0]
      map_add' := by
        intro a b
        apply e.injective
        rw [ea,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,hf] }
  refine ⟨χ,e.symm.continuous.comp hfc,fun h => hx ?_⟩
  have hh : f x = 1 := (e.apply_symm_apply _).symm.trans ((congrArg e h).trans e0)
  exact congrArg (fun z : Circle => (z:ℂ)) hh

theorem from_vector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsAddLeftInvariant] (U : A → E →ₗᵢ[ℂ] E)
    (h0 : ∀ v, U 0 v = v) (ha : ∀ a b v, U (a+b) v = U a (U b v))
    (v : E) (hc : Continuous (fun a => U a v)) (x : A) (hx : U x v ≠ v) :
    ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0 := by
  let u := U x v - v
  have hu : Continuous (fun a => U a u) := by
    simp only [u,map_sub,← ha]
    exact (hc.comp (continuous_id.add continuous_const)).sub hc
  obtain ⟨w,⟨a,hw⟩,he⟩ := exists_eigenvector μ U h0 ha u hu (sub_ne_zero.mpr hx)
  choose z hz using he
  have hw' : w ≠ 0 := fun h => hw (by rw [h,inner_zero_right])
  have hz0 : z 0 = 1 := (smul_left_inj hw').mp (by rw [← hz,h0,one_smul])
  have hza (b c : A) : z (b+c) = z b * z c := by
    apply smul_left_inj hw' |>.mp
    rw [← hz,ha,hz,map_smul,hz,mul_comm,mul_smul]
  have hzn (b : A) : ‖z b‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hw')
    rw [← norm_smul,← hz,LinearIsometry.norm_map,one_mul]
  have hzc : Continuous z := by
    have heq : z = fun b => ⟪U (-b+a) u,w⟫_ℂ / ⟪U a u,w⟫_ℂ := by
      funext b
      rw [ha,inner_move U h0 ha,neg_neg,hz,inner_smul_right,mul_div_cancel_right₀ _ hw]
    rw [heq]
    exact ((hu.comp (continuous_id.neg.add continuous_const)).inner continuous_const).div_const _
  refine circle_char z hzc hz0 hza hzn x ?_
  intro heq
  have hxw : U (-x) w = w := by
    have h := hza (-x) x
    rw [neg_add_cancel,hz0,heq,mul_one] at h
    rw [hz,← h,one_smul]
  apply hw
  unfold u
  rw [map_sub,← ha,add_comm a x,ha,inner_sub_left,inner_move U h0 ha,hxw,sub_self]

end Character

set_option maxHeartbeats 650000 in
theorem separate_point [MetrizableSpace A] (x : A) (hx : x ≠ 0) :
    ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0 := by
  let : MetricSpace A := metrizableSpaceMetric A
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let μ := Measure.addHaar (G := A)
  let U (a : A) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left μ a)
  have h0 (v : Lp ℂ 2 μ) : U 0 v = v := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v (measurePreserving_add_left μ 0)).trans ?_
    simp only [Function.comp_def, zero_add]
    exact Filter.EventuallyEq.rfl
  have ha (a b : A) (v : Lp ℂ 2 μ) : U (a+b) v = U a (U b v) := by
    have h := Lp.compMeasurePreserving_comp_apply v (measurePreserving_add_left μ b)
      (measurePreserving_add_left μ a)
    change Lp.compMeasurePreserving _ _ v = _ at h
    simp only [show (fun t => b+t) ∘ (fun t => a+t) = (fun t => (a+b)+t) by
      funext t; simp only [Function.comp_apply,← add_assoc, add_comm b a]] at h
    exact h
  let F : C(A, ℂ) := ⟨fun t => (dist t 0 : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
  let H : C(A, C(A, ℂ)) := ContinuousMap.curry ⟨fun z => F (z.1+z.2), F.continuous.comp continuous_add⟩
  let J : C(A, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hJ (a : A) : U a (J F) = J (H a) := by
    apply Lp.ext
    exact ((Lp.coeFn_compMeasurePreserving (J F) (measurePreserving_add_left μ a)).trans
      ((measurePreserving_add_left μ a).quasiMeasurePreserving.ae
        (F.coeFn_toLp (p := 2) (𝕜 := ℂ) μ))).trans
        ((H a).coeFn_toLp (p := 2) (𝕜 := ℂ) μ).symm
  refine Character.from_vector μ U h0 ha (J F) ?_ x ?_
  · simp only [hJ]
    exact J.continuous.comp H.continuous
  · rw [hJ]
    intro he
    have ht : H x = F := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ he
    have hh : (dist (x+0) 0 : ℂ) = (dist (0:A) 0 : ℂ) := congrArg (fun f : C(A,ℂ) => f 0) ht
    exact hx (by simpa using hh)

end NilBohr.HKM
