module

public import PMix.FigureBoard

/-! # Attaching the actual exchange to the suspension -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open Filter
open scoped Matrix Topology

variable {n : ℕ} {w r : Fin (n+1) → ℝ}

namespace Layout
variable [NeZero n] (L : Layout w r)

theorem rows : L.board.Rows := by
  have hv := reversal_valid n
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := hv.top_cover (x := w) hx
    exact ⟨i,hi,fun j hj ↦ piece_unique L.pos hj hi (hv.2.2 j).1 (hv.2.2 i).1⟩
  · intro x hx
    have ht : x ∈ Ico 0 (spanLen (reversal n).bottom w) := by
      rw [spanLen_full hv.2.1 (fun j ↦ (hv.2.2 j).2)]
      exact hx
    obtain ⟨i,hi,hh⟩ := piece_exists hv.2.1 ht
    exact ⟨i,hh,fun j hj ↦ piece_unique L.pos hj hh (hv.2.2 j).2 hi⟩
  · have ht := complement w (Fin.last n)
    rw [finish_right,add_zero] at ht
    exact ht
  · have ht := complement w 0
    rw [begin_left,zero_add,add_comm] at ht
    exact ht
  exact retreat w

theorem first_return (p : Strip w) :
    (L.rows.top (L.rows.upMap.base p)).val =
      (reversal n).iet w (L.rows.top p).val := by
  refine (congrArg Subtype.val (L.rows.enter p)).trans ?_
  exact ((reversal_valid n).iet_offset L.pos p.val.1 p.property).symm

end Layout
end PMix.Reversal.Figure
