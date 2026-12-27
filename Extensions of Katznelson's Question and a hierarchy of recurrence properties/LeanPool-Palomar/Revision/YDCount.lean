module
public import Revision.YDStretch

/-! Counting bounded dilations, allowing up to one occurrence per dilation index. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial

theorem count {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i) {b : ℤ} {δ : ℝ} {L : ℕ}
    (h : ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ δ ≤ f (b+k*n))
    {m : ℕ} (hm : 0 < m) :
    m * δ ≤ (L:ℝ) * ∑ i : Fin (width b L * m), f ((i.val:ℤ)+1) := by
  let g : Fin L → Fin m → ℤ := fun k i =>
    b + ((k.val:ℤ)+1)*(stretch b*((i.val:ℤ)+1))
  have he (k : Fin L) : Injective (g k) := by
    intro i j hij
    have hp : (0:ℤ) < stretch b := by unfold stretch; positivity
    simp only [g,add_right_inj,mul_right_inj' (show ((k.val:ℤ)+1) ≠ 0 by omega),
      mul_right_inj' hp.ne'] at hij
    omega
  calc
    _ = ∑ _i : Fin m, δ := by simp
    _ ≤ ∑ i : Fin m, ∑ k : Fin L, f (g k i) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨j,hj,hl,ht⟩ := h (stretch b*((i.val:ℤ)+1))
      let k : Fin L := ⟨j-1,by omega⟩
      have hk : ((k.val:ℤ)+1) = j := by unfold k; simp; omega
      refine le_trans ?_ (single_le_sum (f:=fun k => f (g k i)) (fun _ _ => hf _) (mem_univ k))
      simpa only [g,hk] using ht
    _ = ∑ k : Fin L, ∑ i : Fin m, f (g k i) := sum_comm
    _ ≤ ∑ _k : Fin L, ∑ i : Fin (width b L*m), f ((i.val:ℤ)+1) :=
      sum_le_sum fun k _ => sublist hf (he k) (place hm b k)
    _ = _ := by simp


end Katznelson.Lifting.Averaging.FinitePattern
end
