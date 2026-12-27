module
public import Revision.ZMProject
public import Revision.ZMIterate

/-! The orthogonal projection of a bounded function onto an algebra closure is bounded. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] (A : Subalgebra ℝ (B μ))

theorem bounded_projection (x : B μ) : ∃ u : B μ, u.vec = (room A).starProjection x.vec := by
  let P := (room A).starProjection
  obtain ⟨c,hc⟩ := x.bound
  let b := 2*(|c|+1)
  have hb : 0 < b := by unfold b; positivity
  let M := b⁻¹ • P.comp x.times
  have hm (v : E μ) : M v ∈ room A :=
    (room A).smul_mem _ ((room A).starProjection_apply_mem _)
  have hle (v : E μ) : ‖M v‖ ≤ (1/2 : ℝ)*‖v‖ := by
    change ‖b⁻¹ • (room A).starProjection (x.times v)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb]
    apply ((room A).norm_starProjection_apply_le _).trans
    apply (x.norm_times _ hc).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold b
    linarith [le_abs_self c]
  have ht := multiplier_small (room A) (entry A A.one_mem) M hm hle
    (fun a => b⁻¹ * P x.vec a) (by
      intro v hv
      filter_upwards [Lp.coeFn_smul b⁻¹ (P (x.times v)), multiplier A x v hv] with a ha hx
      change (b⁻¹ • P (x.times v)) a = _
      rw [ha,Pi.smul_apply,smul_eq_mul,show P (x.times v) a = _ from hx,mul_assoc])
  obtain ⟨u,hu⟩ := B.realize (P x.vec) (Lp.aestronglyMeasurable _) hb.le (by
    filter_upwards [ht] with a ha
    rw [norm_mul,Real.norm_eq_abs,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb,mul_one] at ha
    exact ha)
  exact ⟨u,Lp.ext (u.ae.trans hu)⟩
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
