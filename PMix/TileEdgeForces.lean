module

public import PMix.TileEdges

/-! # Rigidity of the phases on the reversal transition graph -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set Filter
open scoped Matrix Topology
variable {n : ℕ} {w r : Fin (n+1) → ℝ} {i k : Fin (n+1)}


theorem edge_forces (hw : ∀ j, 0 < w j) (hf : FreeCuts (reversal n) w)
    (c z : Fin (n+1) → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (he : ∀ i k, Edge w i k → c i = z i * c k) (i : Fin (n+1)) : z i = 1 := by
  have h₀ (j : Fin (n+1)) : c j = c 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      obtain ⟨l,ha,hb⟩ := edge_pair hw hf j
      have hl : z l ≠ 0 := by intro h; simpa [h] using hz l
      exact (mul_left_cancel₀ hl ((he l _ hb).symm.trans (he l _ ha))).trans ih
  obtain ⟨k,hk⟩ := edge_out hw i
  have h₁ : c k ≠ 0 := by intro h; simpa [h] using hc k
  apply mul_right_cancel₀ h₁
  rw [← he i k hk,one_mul,h₀ i,h₀ k]

end PMix.Reversal.Figure
