module
public import Revision.YDStrong

/-! An arithmetic sublist placed in the positive interval contributes no more mass than the whole interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial

theorem sublist {m n : ℕ} {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {g : Fin m → ℤ} (hg : Injective g) (hi : ∀ i, 1 ≤ g i ∧ g i ≤ n) :
    (∑ i, f (g i)) ≤ ∑ j : Fin n, f ((j.val:ℤ)+1) := by
  classical
  let j : Fin m → Fin n := fun i => ⟨(g i - 1).toNat,by have := hi i; omega⟩
  have he (i) : (j i).val + (1:ℤ) = g i := by
    have := hi i
    simp only [j]
    omega
  have hu : Injective j := fun i l h => hg (by rw [← he i,h,he])
  calc
    _ = ∑ i ∈ univ.image j, f ((i.val:ℤ)+1) := by
      rw [sum_image hu.injOn]
      simp_rw [he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)


end Katznelson.Lifting.Averaging.FinitePattern
end
