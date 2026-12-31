module

public import PMix.OrbitFree

/-! # Transitions of the reversal with no connections -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set Filter
open scoped Matrix Topology
variable {n : ℕ} {w r : Fin (n+1) → ℝ} {i k : Fin (n+1)}


def Edge (w : Fin (n+1) → ℝ) (i k : Fin (n+1)) :=
  max (right w i) (left w k) < min (right w i + w i) (left w k + w k)

theorem edge_of (hw : ∀ j, 0 < w j)
    (hr : right w i < left w k + w k) (hl : left w k < right w i + w i) :
    Edge w i k :=
  max_lt (lt_min (lt_add_of_pos_right _ (hw i)) hr)
    (lt_min hl (lt_add_of_pos_right _ (hw k)))

theorem edge_out (hw : ∀ j, 0 < w j) (i : Fin (n+1)) : ∃ k, Edge w i k := by
  have ht := (bounds w hw i).2
  have hb : right w i ∈ base w := ⟨ht.1,(lt_add_of_pos_right _ (hw i)).trans_le ht.2⟩
  obtain ⟨k,hk⟩ := (reversal_valid n).top_cover hb
  exact ⟨k,edge_of hw hk.2 (hk.1.trans_lt (lt_add_of_pos_right _ (hw i)))⟩

theorem edge_pair (hw : ∀ j, 0 < w j) (hf : FreeCuts (reversal n) w) (j : Fin n) :
    ∃ i, Edge w i j.castSucc ∧ Edge w i j.succ := by
  have hu := (bounds w hw j.succ).1
  have hb : left w j.succ ∈ base w :=
    ⟨hu.1,(lt_add_of_pos_right _ (hw j.succ)).trans_le hu.2⟩
  have hl : left w j.castSucc < left w j.succ := by
    rw [advance w j]
    exact lt_add_of_pos_right _ (hw _)
  have hh := ((bounds w hw j.castSucc).1.1).trans_lt hl
  have hv := reversal_valid n
  have ht : left w j.succ ∈ Ico 0 (spanLen (reversal n).bottom w) := by
    rw [spanLen_full hv.2.1 (fun j ↦ (hv.2.2 j).2)]
    exact hb
  obtain ⟨i,_,hi⟩ := piece_exists hv.2.1 ht
  have h₀ : right w i < left w j.succ := lt_of_le_of_ne hi.1 fun h ↦
    hf _ hb hh ⟨i,h.symm⟩ 0 ⟨j.succ,rfl⟩
  refine ⟨i,edge_of hw ?_ (hl.trans hi.2),edge_of hw
    (h₀.trans (lt_add_of_pos_right _ (hw _))) hi.2⟩
  rwa [← advance]

end PMix.Reversal.Figure
