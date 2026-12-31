module

public import PMix.CleanSection

/-! # Widths of the positive return branch, away from the last label -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Width
variable {n : ℕ} {x : Fin (n+1) → ℝ} {i j : Fin (n+1)}

theorem act (i : Fin (n+1)) (S : Finset (Fin (n+1))) (x : Fin (n+1) → ℝ)
    (j : Fin (n+1)) :
    ((1 + block ℝ i S) *ᵥ x) j = x j + if j = i then ∑ a ∈ S, x a else 0 := by
  rw [add_mulVec,one_mulVec,Pi.add_apply,mulVec,dotProduct]
  by_cases h : j = i
  · simp [block,h,ite_mul]
  · simp [block,h,Ne.symm h]

theorem full (hx : ∀ a, 0 < x a) (i : Fin (n+1)) (S : Finset (Fin (n+1))) :
    ∀ j, 0 < ((1 + block ℝ i S) *ᵥ x) j := by
  intro j
  rw [act]
  exact add_pos_of_pos_of_nonneg (hx j) (by split; exact sum_nonneg fun a _ ↦ (hx a).le; exact le_rfl)

theorem stable (hj : j < Fin.last n) (h : j ≠ i) :
    (detour ℝ i *ᵥ x) j = x j := by
  rw [detour,topStart_eq,bottomSweep_eq,topEnd_eq,← mulVec_mulVec,← mulVec_mulVec]
  simp only [act,ite_eq_right hj.ne,ite_eq_right h,add_zero]

theorem increase (hx : ∀ a, 0 < x a) (h : i < j) (hj : j < Fin.last n) :
    x j < (detour ℝ i *ᵥ x) i := by
  let y := (1 + block ℝ (Fin.last n) (Ico i (Fin.last n))) *ᵥ x
  have hy : ∀ a, 0 < y a := full hx _ _
  have he : y j = x j := by simp [y,act,hj.ne]
  rw [detour,topStart_eq,bottomSweep_eq,topEnd_eq,← mulVec_mulVec,← mulVec_mulVec,
      act,ite_eq_right (h.trans hj).ne,add_zero,act,ite_eq_left rfl,← he]
  exact lt_of_le_of_lt (single_le_sum (f := y) (fun a _ ↦ (hy a).le) (mem_Ioi.mpr h))
    (lt_add_of_pos_left _ (hy i))

end Width
end PMix.Reversal
