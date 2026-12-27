module
public import Revision.ZDiscrete

/-! Only finitely many commuting orthogonal projections can act on a given finite-dimensional solution space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
theorem finitely_many {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type} (T : α → Module.End ℝ E)
    (hi : ∀ a x, T a (T a x) = T a x)
    (hs : ∀ a x y, ⟪T a x,y⟫ = ⟪x,T a y⟫)
    (hc : ∀ a b x, T a (T b x) = T b (T a x)) : (Set.range T).Finite := by
  let F (a : α) := LinearMap.toContinuousLinearMap (T a)
  have hb (a : α) : ‖F a‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hm := real_inner_le_norm (T a x) x
    rw [← hi a x,hs,hi,real_inner_self_eq_norm_sq] at hm
    change ‖T a x‖ ≤ 1 * ‖x‖
    nlinarith [norm_nonneg x,norm_nonneg (T a x)]
  have htb : TotallyBounded (Set.range F) := by
    refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).totallyBounded.subset ?_
    rintro _ ⟨a,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb _
  have hf : (Set.range F).Finite := by
    apply discrete_family htb
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hd
    ext x
    exact (close (hi a) (hi b) (hc a b) hd x).symm.trans
      ((hc b a x).trans (close (hi b) (hi a) (hc b a) (by rwa [dist_comm]) x))
  exact (hf.image LinearMap.toContinuousLinearMap.symm).subset (by
    rintro _ ⟨a,rfl⟩; exact ⟨_,⟨a,rfl⟩,LinearMap.toContinuousLinearMap.symm_apply_apply _⟩)

end Katznelson.Lifting.Averaging.ZeroMean
end
