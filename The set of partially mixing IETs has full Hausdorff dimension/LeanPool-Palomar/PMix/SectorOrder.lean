module

public import PMix.SectorWidth

/-! # Widths of the positive return branch, away from the last label -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Width
variable {n : ℕ} {x : Fin (n+1) → ℝ} {i j : Fin (n+1)}

theorem run_pos (hx : ∀ a, 0 < x a) (l : List (Fin (n+1))) :
    ∀ j, 0 < ((l.map (detour ℝ)).prod *ᵥ x) j := by
  induction l with
  | nil => simpa using hx
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,detour,topStart_eq,bottomSweep_eq,topEnd_eq,
        ← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    exact full (full (full ih _ _) _ _) _ _

theorem run_order (hx : ∀ a, 0 < x a) {l : List (Fin (n+1))}
    (hl : l.Pairwise (· ≤ ·)) (hi : i ∈ l) (h : i < j) (hj : j < Fin.last n) :
    ((l.map (detour ℝ)).prod *ᵥ x) j < ((l.map (detour ℝ)).prod *ᵥ x) i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons,List.prod_cons,← mulVec_mulVec]
    by_cases ha : i = a
    · subst a
      rw [stable hj h.ne']
      exact increase (run_pos hx l) h hj
    have hi' := (List.mem_cons.mp hi).resolve_left ha
    have ha' := lt_of_le_of_lt (hl.1 i hi') h
    rw [stable hj ha'.ne',stable (h.trans hj) ha]
    exact ih hl.2 hi'

theorem order (hx : ∀ a, 0 < x a) (h : i < j) (hj : j < Fin.last n) :
    (product ℝ (positiveWord n) *ᵥ x) j < (product ℝ (positiveWord n) *ᵥ x) i := by
  rw [product_positiveWord,positiveLoop,← mulVec_mulVec]
  have ht : ∀ j, 0 < (topLoop ℝ n *ᵥ x) j := by
    rw [topLoop,topStart_eq]
    exact full hx _ _
  exact run_order ht (pairwise_sort _ _) (by simpa only [mem_sort,mem_Iio] using h.trans hj) h hj

end Width
end PMix.Reversal
