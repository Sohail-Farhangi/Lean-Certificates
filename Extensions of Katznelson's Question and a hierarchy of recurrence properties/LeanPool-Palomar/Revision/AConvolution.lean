module
public import Revision.AWeights

/-! Independent finite samples, and convolution with its exact support and mass. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

namespace Weight

def atTime (t : ℤ) : Weight := ⟨Unit,inferInstance,fun _ => 1,fun _ => t,
  fun _ => zero_le_one,by simp⟩

def mix (α β : Weight) : Weight where
  I := α.I × β.I
  finite := inferInstance
  w i := α.w i.1 * β.w i.2
  t i := α.t i.1 + β.t i.2
  nn i := mul_nonneg (α.nn _) (β.nn _)
  mass := by simp [Fintype.sum_prod_type,← Finset.mul_sum,α.mass,β.mass]

theorem on_mix {α β : Weight} {V : Times} (h : Windows V) {r : ℕ}
    (ha : α.On (V (r+1))) (hb : β.On (V (r+1))) : (α.mix β).On (V r) :=
  fun _ => h.plus _ _ (ha _) _ (hb _)

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem avg_mix (α β : Weight) (f : ℤ → E) :
    (α.mix β).avg f = α.avg (fun a => β.avg (fun b => f (a+b))) := by
  change ∑ i : α.I × β.I, (α.w i.1 * β.w i.2) • f (α.t i.1 + β.t i.2) = _
  rw [Fintype.sum_prod_type]
  simp only [avg,mul_smul,Finset.smul_sum]

theorem avg_swap (α β : Weight) (f : ℤ → E) : (α.mix β).avg f = (β.mix α).avg f := by
  rw [avg_mix,avg_mix]
  simp only [avg,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_comm,add_comm]

theorem avg_const (α : Weight) (x : E) : α.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_smul,α.mass,one_smul]
end Weight

end Katznelson.Lifting.Averaging
end
