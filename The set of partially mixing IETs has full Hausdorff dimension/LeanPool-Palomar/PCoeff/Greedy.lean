module

public import PCoeff.Combo

/-! # A deterministic greedy prefix bound -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare


open Finset
def cost (g : ℤ → ℝ) (l : ℤ) (n : ℕ) := ∑ i ∈ range n, g (l+i)

theorem cost_split (g : ℤ → ℝ) (l : ℤ) (j m : ℕ) :
    cost g l (j+m) = cost g l j + cost g (l+j) m := by
  simp only [cost,sum_range_add,Nat.cast_add,add_assoc]

theorem cost_nn {g : ℤ → ℝ} (h : ∀ i, 0 ≤ g i) (l : ℤ) (n : ℕ) : 0 ≤ cost g l n :=
  sum_nonneg fun _ _ ↦ h _

theorem greedy {f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {C : ℝ} {N : ℕ}
    (h : ∀ l m n, f l (m+n) ≤ f l m + f (l+m) n)
    (hf : ∀ l n, n ≤ N → f l n ≤ C) (hg : ∀ i, 0 ≤ g i)
    (hp : ∀ l n, N < n → ∃ j, 0 < j ∧ j ≤ n ∧ f l j ≤ cost g l j)
    (l : ℤ) (n : ℕ) : f l n ≤ C + cost g l n := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    rcases le_or_gt n N with hn | hn
    · exact (hf l n hn).trans (le_add_of_nonneg_right (cost_nn hg l n))
    obtain ⟨j,hj,hjn,hj'⟩ := hp l n hn
    have hr := ih (n-j) (by omega) (l+j)
    have hx := h l j (n-j)
    have he := cost_split g l j (n-j)
    rw [Nat.add_sub_of_le hjn] at hx he
    linarith only [hr,hx,he,hj']

end Rare
end PMix.Fixed
