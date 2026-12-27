module
public import Revision.XDBlock
public import Revision.XDRemove
public import Revision.XITarget

/-! Select a derivative subset, acting independently on each factor of a pure tensor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

variable [Fintype I]
def parts (s : I → Bool) : Module.End ℚ (M I) :=
  (∏ i ∈ univ.filter (fun i => s i), diffOp ℚ i).val

theorem parts_off (p : M I) : parts (off I) p = p := by simp [parts,off]

theorem parts_pure (s : I → Bool) (v : I → R) :
    parts s (purePoly v) = purePoly (fun i => takeD (s i) (v i)) := by
  classical
  unfold parts purePoly
  rw [diff_blocks (fun i : I => i) (fun i => atX i (v i))]
  · refine Finset.prod_congr rfl ?_
    intro i _
    cases h : s i <;> simp [h,partial_atX,takeD]
  intro i j h
  simp [partial_atX,h]


end Katznelson.Substitutions
end
