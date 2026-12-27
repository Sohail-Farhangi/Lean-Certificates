module
public import Revision.ZMRoom
public import Revision.ZMClosed

/-! Projection through a multiplier in the algebra, then extension by the closed multiplication identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ]
variable (A : Subalgebra ℝ (B μ))
theorem intertwine {x : B μ} (hx : x.vec ∈ room A) (v : E μ) :
    (room A).starProjection (x.times v) = x.times ((room A).starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (close_mul A hx ((room A).starProjection_apply_mem v))
  intro w hw
  rw [← map_sub,x.adj]
  exact (room A).starProjection_inner_eq_zero v _ (close_mul A hx hw)

theorem multiplier (x : B μ) (v : E μ) (hv : v ∈ room A) :
    ∀ᵐ a ∂μ, (room A).starProjection (x.times v) a =
      (room A).starProjection x.vec a * v a := by
  refine extend_mul (S:=↑(A.toSubmodule.map (B.lin μ))) hv
    ((room A).starProjection.comp x.times) ((room A).starProjection x.vec) ?_
  rintro _ ⟨y,hy,rfl⟩
  change ∀ᵐ a ∂μ, (room A).starProjection (x.times y.vec) a =
    (room A).starProjection x.vec a * y.vec a
  rw [B.times_vec,mul_comm,← B.times_vec,intertwine A (entry A hy)]
  filter_upwards [y.times_ae ((room A).starProjection x.vec),y.ae] with a ha hb
  rw [ha,hb,mul_comm]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
