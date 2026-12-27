module
public import Revision.XSCoefficients

/-! The ordinary averages in §21 start at one, have M terms, and are normalized by M. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

namespace Weight

theorem Ordinary.display {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℤ → E} {L : E} (h : Ordinary f L) :
    Tendsto (fun M : ℕ => (M:ℝ)⁻¹ • ∑ i ∈ Finset.range M, f ((i:ℤ)+1))
      atTop (𝓝 L) := by
  have ht : Tendsto (fun M : ℕ => M-1) atTop atTop := by
    exact tendsto_atTop.2 fun k => Filter.eventually_atTop.2 ⟨k+1,by intro m hm; omega⟩
  apply (h.tendsto.comp ht).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  cases M with
  | zero => omega
  | succ m =>
    simp only [comp_apply,Nat.succ_sub_one,Nat.cast_succ]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f ((i:ℤ)+1)),Finset.smul_sum]
    rfl

end Weight

end Katznelson.Lifting.Averaging
end
