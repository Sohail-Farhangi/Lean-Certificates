module

public import PMix.Jump
public import PMix.ReversalPaths

/-! # Every return to the reversal preserves its intersection form -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Reversal
open PMix.Rauzy

variable {n : ℕ}

theorem jump_form (x : Fin (n+1) → ℝ) :
    (reversal n).jump x = form ℝ (n+1) *ᵥ x := by
  have hp := reversal_valid n
  have ht : (increasing n).Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hb : (reversal n).bottom.Pairwise (fun i j ↦ Fin.revPerm i < Fin.revPerm j) :=
    List.pairwise_reverse.mpr (ht.imp fun h ↦ Fin.rev_lt_rev.mpr h)
  funext i
  rw [Rows.jump,position_eq_cut 1 x hp.1 (fun j ↦ (hp.2.2 j).1) ht,
    position_eq_cut Fin.revPerm x hp.2.1 (fun j ↦ (hp.2.2 j).2) hb,
    cut,cut,sum_filter,sum_filter,← sum_sub_distrib]
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  change (if j.rev < i.rev then x j else 0) - (if j < i then x j else 0) =
    form ℝ (n+1) i j * x j
  simp only [Fin.rev_lt_rev]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt,form_above ℝ h]
  · simp [h]
  · simp [h,h.not_gt,form_below ℝ h]

theorem eq_of_mulVec_pos {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ x, (∀ i, 0 < x i) → M *ᵥ x = N *ᵥ x) : M = N := by
  have hu := h 1 (fun _ ↦ zero_lt_one)
  ext i j
  have he := h (1 + Pi.single j 1) (by
    intro t
    simp only [Pi.add_apply,Pi.one_apply,Pi.single_apply]
    split <;> norm_num)
  rw [mulVec_add,mulVec_add,hu,add_right_inj,mulVec_single_one,mulVec_single_one] at he
  exact congrFun he i

theorem loop_symplectic {l : List (Arrow (Fin (n+1)))}
    (h : Walk (reversal n) l (reversal n)) :
    (product ℝ l)ᵀ * form ℝ (n+1) * product ℝ l = form ℝ (n+1) := by
  apply eq_of_mulVec_pos
  intro x hx
  have he := h.jump (reversal_valid n) (h.width_iff.mpr ⟨hx,rfl⟩)
  rw [jump_form,jump_form] at he
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_transpose,← he]

end PMix.Reversal
