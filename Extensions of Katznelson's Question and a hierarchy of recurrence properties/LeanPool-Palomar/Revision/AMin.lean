module
public import Revision.ATower
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Hilbert geometry: least distance and the diameter estimate near the bottom of a convex set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bottom [CompleteSpace E] {C : Set E} (hc : IsClosed C)
    (hv : Convex ℝ C) (hne : C.Nonempty) : ∃ x ∈ C, ∀ y ∈ C, ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  obtain ⟨x,hx,h⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv 0
  simp only [zero_sub,norm_neg] at h
  refine ⟨x,hx,fun y hy => pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  rw [h]
  exact ciInf_le (f:=fun z : C => ‖z.val‖)
    ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨y,hy⟩

theorem diameter {C : Set E} (hv : Convex ℝ C)
    {a b : ℝ} (hl : ∀ y ∈ C, a ≤ ‖y‖ ^ 2)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hx' : ‖x‖^2 ≤ b) (hy' : ‖y‖^2 ≤ b) :
    dist x y ≤ Real.sqrt (4*(b-a)) := by
  have hh : (2:ℝ)⁻¹ • (x+y) ∈ C := by
    rw [smul_add]
    exact hv hx hy (by norm_num) (by norm_num) (by norm_num)
  have he := hl _ hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at he
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_norm]
  nlinarith [parallelogram_law_with_norm ℝ x y]

end Katznelson.Lifting.Averaging
end
