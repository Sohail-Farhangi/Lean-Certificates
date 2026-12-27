module
public import Revision.ZMVector
public import Revision.ZMPowers

/-! Self-adjoint multiplication by a bounded real function. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
namespace B
variable [IsFiniteMeasure μ]
def times (x : B μ) : E μ →L[ℝ] E μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 ((x.mem ∞).toLp x.rep)
theorem times_ae (x : B μ) (v : E μ) : ∀ᵐ a ∂μ, x.times v a = x.rep a * v a := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2)
    ((x.mem ∞).toLp x.rep) v
  filter_upwards [h,(x.mem ∞).coeFn_toLp] with a ha ha'
  change x.times v a = ((x.mem ∞).toLp x.rep) a * v a at ha
  rwa [ha'] at ha
theorem times_vec (x y : B μ) : x.times y.vec = (x*y).vec := by
  apply Lp.ext
  filter_upwards [x.times_ae y.vec,y.ae,(x*y).ae,x.mul y] with a h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
theorem adj (x : B μ) (v w : E μ) : ⟪x.times v,w⟫ = ⟪v,x.times w⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [x.times_ae v,x.times_ae w] with a ha hb
  rw [ha,hb,Real.inner_apply,Real.inner_apply]
  ring
theorem norm_times (x : B μ) (v : E μ) {c : ℝ} (hc : ∀ a, ‖x.rep a‖ ≤ c) :
    ‖x.times v‖ ≤ c * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [x.times_ae v] with a ha
  rw [ha,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)
end B
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
