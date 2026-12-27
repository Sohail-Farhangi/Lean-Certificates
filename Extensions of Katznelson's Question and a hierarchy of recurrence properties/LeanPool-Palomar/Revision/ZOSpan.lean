module
public import Revision.AReturn

/-! A stationary Gram array defines an isometry on the span of the array, without choosing bases. -/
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
def Graph := Submodule.span ℝ (Set.range (fun a => (v a,v (a+b 1))))
def Field := Submodule.span ℝ (Set.range v)

theorem graph_entry (a : Pair) : (v a,v (a+b 1)) ∈ Graph v :=
  Submodule.subset_span ⟨a,rfl⟩

theorem balance (h : ∀ i j, ⟪v i,v j⟫ = ⟪v (i+b 1),v (j+b 1)⟫)
    {x y : E × E} (hx : x ∈ Graph v) (hy : y ∈ Graph v) :
    ⟪x.1,y.1⟫ = ⟪x.2,y.2⟫ := by
  unfold Graph at hx hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [Prod.fst_add,Prod.snd_add,inner_add_left,inner_add_left,h,k]
  | smul _ _ _ h => rw [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_left,h]
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [Prod.fst_add,Prod.snd_add,inner_add_right,inner_add_right,h,k]
    | smul _ _ _ h => rw [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,real_inner_smul_right,h]
    | mem u hu => obtain ⟨j,rfl⟩ := hu; exact h i j

theorem first {x : E × E} (hx : x ∈ Graph v) : x.1 ∈ Field v ∧ x.2 ∈ Field v := by
  unfold Graph at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  | add _ _ _ _ h k => exact ⟨(Field v).add_mem h.1 k.1,(Field v).add_mem h.2 k.2⟩
  | smul c _ _ h => exact ⟨(Field v).smul_mem c h.1,(Field v).smul_mem c h.2⟩
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    exact ⟨Submodule.subset_span ⟨j,rfl⟩,Submodule.subset_span ⟨_,rfl⟩⟩
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
