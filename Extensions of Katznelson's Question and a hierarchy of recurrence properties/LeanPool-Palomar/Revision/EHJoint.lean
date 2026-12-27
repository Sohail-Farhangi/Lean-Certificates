module
public import Revision.EHScale

/-! Subadditivity on a slice of any mass, including zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



variable {A B : Type} [Fintype A] [Fintype B]

theorem total_div {I : Type} [Fintype I] (p : I → ℝ) (s : ℝ) :
    (∑ i, p i) / s = ∑ i, p i / s := by simp only [div_eq_mul_inv, sum_mul]

theorem unnormalized_joint (w : A × B → ℝ) (hw : ∀ z, 0 ≤ w z)
    (s : ℝ) (hs : ∑ z, w z = s) :
    shannonEntropy w - s * Real.log s ≤
      shannonEntropy (fun a => ∑ b, w (a,b)) + shannonEntropy (fun b => ∑ a, w (a,b)) := by
  have h0 : 0 ≤ s := hs ▸ sum_nonneg fun z _ => hw z
  rcases h0.eq_or_lt with h|h
  · have hz (a : A × B) : w a = 0 :=
      le_antisymm ((single_le_sum (fun z _ => hw z) (mem_univ a)).trans_eq
        (hs.trans h.symm)) (hw a)
    simp [shannonEntropy,hz,← h]
  have he : (∑ z, w z / s) = 1 := by rw [← total_div,hs,div_self h.ne']
  have hh := mul_le_mul_of_nonneg_left
    (shannonEntropy_joint_le _ (fun z => div_nonneg (hw z) h.le) he) h.le
  have ha : (∑ a, ∑ b, w (a,b)) = s := by rwa [Fintype.sum_prod_type] at hs
  have hb : (∑ b, ∑ a, w (a,b)) = s := sum_comm.trans ha
  simp only [← total_div,mul_add,rescale_entropy w s h hs,
    rescale_entropy (fun a => ∑ b, w (a,b)) s h ha,
    rescale_entropy (fun b => ∑ a, w (a,b)) s h hb] at hh
  linarith

end Katznelson.TailBound
end
