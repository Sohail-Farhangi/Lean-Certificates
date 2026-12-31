module

public import PCoeff.GateEscape
public import PMix.Rounding
public import PMix.Hits

/-! # Reconstructing the rounded lattice trajectory -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}


def snap (x : Row k) := integerRow (fun i ↦ round (x i))

theorem grid (x : Row k) : Grid (snap x) := ⟨_,rfl⟩

theorem err (x : Row k) : ‖snap x - x‖ ≤ 1 := by
  apply bound_row zero_le_one
  intro i
  rw [Pi.sub_apply,abs_sub_comm]
  exact (abs_sub_round _).trans (by norm_num)

theorem nearest (hz : Grid z) : ‖snap x - x‖ ≤ ‖z-x‖ := by
  obtain ⟨u,rfl⟩ := hz
  apply bound_row (norm_nonneg _)
  intro i
  apply le_trans _ (abs_entry _ i)
  rw [Pi.sub_apply,Pi.sub_apply,abs_sub_comm,abs_sub_comm (integerRow u i)]
  exact round_le _ _

theorem near (h : ¬ away a x) : ‖snap x - x‖ ≤ a := by
  unfold away at h
  push Not at h
  obtain ⟨z,hz,hh⟩ := h
  exact (nearest hz).trans hh

end PMix.Window.Gate
