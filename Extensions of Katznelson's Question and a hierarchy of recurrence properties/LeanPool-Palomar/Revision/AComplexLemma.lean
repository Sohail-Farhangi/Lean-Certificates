module
public import Revision.AComplex

/-! Lemma 21.2, simultaneous complex version. The projection is onto the same invariant functions over the reals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
theorem lemma21_2_complex {V : Times} (h : Windows V) {ι : Type} [Fintype ι]
    (P : ι → Plane) (hj : ∀ i, Joint (P i)) (x : ∀ i, (P i).HC) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ α : Weight, α.On (V r) ∧
      ∀ i, dist (α.avg (fun n => (P i).CU (b n) (x i))) ((P i).CP.proj (x i)) < ε := by
  let m : ι → Model V := fun i =>
    ⟨(P i).HC,inferInstance,inferInstance,inferInstance,(P i).CP,x i,
     (P i).detects (joint_rigidity h (hj i))⟩
  exact Model.together h m he r

end Katznelson.Lifting.Averaging
end
