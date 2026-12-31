module

public import PCoeff.RankBand

/-! # Bounding a difference of cumulative counts from its downward jumps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


theorem rank_lip (hh : Function.Injective (fun l : ℕ ↦ T^[l] a))
    (hs : s ≤ t) (ha : ∀ l < n, T^[l] a < t → T^[l] a ≤ s) :
    rank T n a t ≤ rank T n a s + 1 := by
  by_cases he : ∃ j < n, T^[j] a = s
  · obtain ⟨j,hj,rfl⟩ := he
    have hw : ∑ i ∈ Finset.range n, (if i=j then (1:ℝ) else 0) = 1 := by simp [hj]
    rw [rank,rank,← hw,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : i = j
    · subst i; simp [probe]; split <;> norm_num
    have h' := ha i (Finset.mem_range.mp hi)
    have hne := hh.ne h
    rw [ite_eq_right h]
    by_cases ht : T^[i] a < t
    · simp [probe,ht,lt_of_le_of_ne (h' ht) hne]
    simp [probe,ht,not_lt_of_ge (le_trans hs (not_lt.mp ht))]
  push Not at he
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply Finset.sum_le_sum
  intro i hi
  by_cases ht : T^[i] a < t
  · have hi' := Finset.mem_range.mp hi
    simp [probe,ht,lt_of_le_of_ne (ha i hi' ht) (he i hi')]
  simp [probe,ht,not_lt_of_ge (le_trans hs (not_lt.mp ht))]

end RankBand

end PMix.Fixed
