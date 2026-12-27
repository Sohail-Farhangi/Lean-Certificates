module
public import Revision.XWDifference

/-! If an increment is constant, every integer multiple of that increment is obtained by addition in the target group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {G : Type} [AddCommGroup G] {f : ℤ → G} {d : ℕ} {h a : ℤ}

theorem scale {c : G} (hc : ∀ n, diff f a n = c) (k n : ℤ) :
    diff f (k*a) n = k • c := by
  have hp : Function.Periodic (fun i : ℤ => f (n+i*a) - i • c) 1 := by
    intro i
    simp only [add_mul,one_mul,← add_assoc,add_zsmul,one_zsmul]
    have he := sub_eq_iff_eq_add.mp (hc (n+i*a))
    rw [he]
    abel
  have he := one _ hp k
  simp only [zero_mul,add_zero,zero_smul,sub_zero] at he
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _))

theorem cyclic_diff (hf : Cycles f) (h : ℤ) : Cycles (diff f h) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨a,ha,fun i => ?_⟩
  unfold diff
  rw [add_right_comm i a h,he,he]


end Katznelson.Lifting.Averaging.Phase
end
