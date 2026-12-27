module
public import Revision.UWComp

/-! Quadratic form, symmetry and kernel of the averaged operator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

variable {K E : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure K) [IsFiniteMeasure μ] (v : K → E) (hv : Continuous v)

include hv

omit [CompleteSpace E] in
theorem eval_S (a : E) : S μ v a = ∫ k, ⟪v k,a⟫ • v k ∂μ := by
  unfold S
  rw [ContinuousLinearMap.integral_apply (iD μ v hv)]
  simp only [D,rankOne_apply]

theorem value_S (a b : E) :
    ⟪b,S μ v a⟫ = ∫ k, ⟪v k,a⟫ * ⟪v k,b⟫ ∂μ := by
  have hi : Integrable (fun k => ⟪v k,a⟫ • v k) μ := by
    exact ((hv.inner continuous_const).smul hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [eval_S μ v hv,← integral_inner hi]
  simp only [real_inner_smul_right,real_inner_comm b]

theorem symmetric_S : (S μ v).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪S μ v x,y⟫ = ⟪x,S μ v y⟫
  rw [real_inner_comm y, value_S μ v hv, value_S μ v hv]
  apply integral_congr_ae
  filter_upwards with k
  exact mul_comm _ _

theorem kernel_S [μ.IsOpenPosMeasure] (x : E) (hx : S μ v x = 0) (k : K) :
    ⟪v k,x⟫ = 0 := by
  let f (k : K) : ℝ := ⟪v k,x⟫ * ⟪v k,x⟫
  have hc : Continuous f := (hv.inner continuous_const).mul (hv.inner continuous_const)
  have hi : ∫ i, f i ∂μ = 0 := by
    unfold f
    rw [← value_S μ v hv x x,hx,inner_zero_right]
  have he := (integral_eq_zero_iff_of_nonneg (f:=f) (fun _ => mul_self_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hi
  exact mul_self_eq_zero.mp (congrFun ((hc.ae_eq_iff_eq μ continuous_const).mp he) k)


end Spectral

end Katznelson.Lifting
end
