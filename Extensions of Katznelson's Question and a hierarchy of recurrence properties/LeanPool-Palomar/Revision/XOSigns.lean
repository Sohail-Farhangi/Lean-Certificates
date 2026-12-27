module
public import Revision.XOCube

/-! Four continuous tests have a point at which all four odd differences coincide. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.Antipodes
open Finset
open Set Filter Topology Function
open TopologicalSpace

open scoped Quaternion
open Cubical Spin

theorem common (g : Fin 4 → Spin → ℝ) (hc : ∀ i, Continuous (g i)) :
    ∃ y : Spin, ∀ i, g i y - g i (rot (root 2)*y) = g 0 y - g 0 (rot (root 2)*y) := by
  let d (i : Fin 4) (x : Cubical.Space 3) := g i (lift x) - g i (lift (-x))
  let f : Cubical.Space 3 → Fin 3 → ℝ := fun x i => d i.succ x - d 0 x
  have hd (i) : ContinuousOn (d i) S := by
    refine ((hc i).comp_continuousOn cont).sub ((hc i).comp_continuousOn
      (cont.comp continuous_neg.continuousOn ?_))
    intro x hx
    simpa only [S,Metric.mem_sphere,dist_zero_right,norm_neg] using hx
  have hf : ContinuousOn f S := continuousOn_pi.mpr fun i => (hd i.succ).sub (hd 0)
  have ho (x) : f (-x) = -f x := by
    funext i
    simp only [Pi.neg_apply,f,d,neg_neg]
    ring
  obtain ⟨x,hx,he⟩ := odd_zero f ho hf
  refine ⟨lift x,fun i => ?_⟩
  rw [← odd hx]
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact sub_eq_zero.mp (congrFun he j)


end Katznelson.Revised.Antipodes
end
