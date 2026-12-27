module
public import Revision.ZOBij

/-! Realization of the shift by a single orthogonal transformation on the span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (v : Pair → E)
def row (a : Pair) : Field v := ⟨v a,Submodule.subset_span ⟨a,rfl⟩⟩
theorem isometry [FiniteDimensional ℝ E] (h : ∀ i j, ⟪v i,v j⟫ = ⟪v (i+b 1),v (j+b 1)⟫) :
    ∃ L : Field v ≃ₗᵢ[ℝ] Field v, ∀ a, L (row v a) = row v (a+b 1) := by
  let e := LinearEquiv.ofBijective (left v) (bij v h)
  let f := (right v).comp e.symm.toLinearMap
  have hi (x : Field v) : ‖f x‖ = ‖x‖ := by
    obtain ⟨w,rfl⟩ := e.surjective x
    change ‖right v (e.symm (e w))‖ = ‖left v w‖
    rw [e.symm_apply_apply]
    change ‖w.val.2‖ = ‖w.val.1‖
    have hh := balance v h w.property w.property
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg w.val.1,norm_nonneg w.val.2]
  let m : Field v →ₗᵢ[ℝ] Field v := ⟨f,hi⟩
  have hs := (LinearMap.injective_iff_surjective (f:=f)).mp m.injective
  refine ⟨LinearIsometryEquiv.ofSurjective m hs,fun a => ?_⟩
  change right v (e.symm (e ⟨_,graph_entry v a⟩)) = _
  rw [e.symm_apply_apply]
  rfl
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
