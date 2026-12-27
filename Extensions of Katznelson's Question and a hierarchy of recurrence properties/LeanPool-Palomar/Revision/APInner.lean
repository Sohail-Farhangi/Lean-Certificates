module
public import Revision.APTools

/-! Barycenters, real inner products and the quadratic Jensen estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Weight
variable (α β : Weight)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair (f g : ℤ → E) : ⟪α.avg f,β.avg g⟫ =
    α.avg (fun a => β.avg (fun c => ⟪f a,g c⟫)) := by
  simp only [avg,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairL (f : ℤ → E) (x : E) :
    ⟪α.avg f,x⟫ = α.avg (fun a => ⟪f a,x⟫) := by
  simp only [avg,sum_inner,real_inner_smul_left,smul_eq_mul]

theorem jensen (f : ℤ → E) : ‖α.avg f‖^2 ≤ α.avg (fun n => ‖f n‖^2) := by
  let x := α.avg f
  have h : α.avg (fun n => ⟪f n,x⟫ + ⟪f n,x⟫) ≤
      α.avg (fun n => ‖f n‖^2 + ‖x‖^2) := by
    apply α.monotone
    intro i
    have hs := sq_nonneg ‖f (α.t i) - x‖
    rw [norm_sub_sq_real] at hs
    linarith
  rw [α.avg_add,α.avg_add,← α.pairL,α.avg_const,show α.avg f = x from rfl,
    real_inner_self_eq_norm_sq] at h
  change ‖x‖ ^2 ≤ _
  linarith

theorem displace (f g : ℤ → E) :
    dist (α.avg f) (α.avg g)^2 ≤ α.avg (fun n => dist (f n) (g n)^2) := by
  simp only [dist_eq_norm]
  rw [← α.avg_sub]
  exact α.jensen _
end Weight

end Katznelson.Lifting.Averaging
end
