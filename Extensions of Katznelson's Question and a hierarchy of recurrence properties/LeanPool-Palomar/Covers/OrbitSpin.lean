module
public import Covers.Drive

/-! Fixed marginal lengths determine a single orbit of the independent spins. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

open Belief
open Answer (Ribbon)
open scoped Quaternion
variable {S : Set Profile}

def bare (μ : Law S) : State S := ((Ribbon.flat μ,1),1)

theorem bare_cont : Continuous (bare (S:=S)) :=
  (Ribbon.flat_cont.prodMk continuous_const).prodMk continuous_const

theorem polar (x : ℍ) : ∃ w : Spin, ‖x‖ • (1:ℍ) * w.val = x := by
  by_cases h : ‖x‖ = 0
  · rw [norm_eq_zero.mp h]
    exact ⟨1,by simp⟩
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ h]
  refine ⟨Iris.unit w (by rw [hw,one_pow]),?_⟩
  change ‖x‖ • (1:ℍ) * w = _
  rw [smul_mul_assoc,one_mul]
  exact smul_inv_smul₀ h x

theorem paint_twice (u k : Locks) (z : State S) : paint k (paint u z) = paint (u*k) z := by
  refine Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl (funext fun v => ?_))) ?_) (funext fun v => ?_)
  · exact mul_assoc (z.1.1.lane v) (answer u v).val (answer k v).val
  · exact mul_assoc z.1.2 (top u) (top k)
  · exact mul_assoc (z.2 v) (guard u v) (guard k v)

end Katznelson.Eleven.Refreshing
end
