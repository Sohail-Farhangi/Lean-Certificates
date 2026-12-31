module

public import PMix.FigureLeft

/-! # The ordered cuts of the two reversal rows -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open scoped Matrix

variable {n : ℕ} (w : Fin (n+1) → ℝ)

theorem complement (i : Fin (n+1)) : left w i + w i + right w i = total w := by
  have hv := reversal_valid n
  have he : spanLen (increasing n) w = total w :=
    spanLen_full hv.1 (fun j ↦ (hv.2.2 j).1) w
  change position (increasing n) w i + w i + position (increasing n).reverse w i = _
  rw [← he,increasing_at i,position_at _ _ (by simp [before]),
    List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
    List.singleton_append,position_at _ _ (by simp [descending])]
  simp [spanLen,add_assoc]

theorem finish_right : right w (Fin.last n) = 0 := by
  change position (increasing n).reverse w (Fin.last n) = _
  rw [increasing_last]
  simp [position]

theorem retreat (i : Fin n) : right w i.castSucc = right w i.succ + w i.succ := by
  linarith [complement w i.castSucc,complement w i.succ,advance w i]

theorem bounds (hw : ∀ i, 0 < w i) (i : Fin (n+1)) :
    (0 ≤ left w i ∧ left w i + w i ≤ total w) ∧
    (0 ≤ right w i ∧ right w i + w i ≤ total w) := by
  have ha : 0 ≤ left w i := position_nonneg _ _ hw
  have hb : 0 ≤ right w i := position_nonneg _ _ hw
  exact ⟨⟨ha,by linarith [complement w i]⟩,⟨hb,by linarith [complement w i]⟩⟩

end PMix.Reversal.Figure
