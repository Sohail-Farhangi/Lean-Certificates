module
public import Katznelson.StatusChecks

/-! Horizontal motion and the antipodal chord estimate in either orientation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ} (C : Kit B w β K U δ)

/-- The three horizontal inequalities involve the actual real statuses,
unit complex values and real angles. The bounds are symmetric. -/
theorem horizontal_values {x x' : C.X} (h : C.G x x' ∨ C.G x' x)
    (y : C.MasksAt) (i : I) (b : Fin (B i)) :
    let f := C.board x y i
    let g := C.board x' y i
    |scores g b - scores f b| < δ ∧ ‖phase g b - phase f b‖ < δ ∧
      |theta g b - theta f b| < δ := by
  have hp : C.η < δ := (le_max_right _ _).trans_lt C.precision
  have forward {a c : C.X} (he : C.G a c) :
      |scores (C.board c y i) b - scores (C.board a y i) b| < δ ∧
      ‖phase (C.board c y i) b - phase (C.board a y i) b‖ < δ ∧
      |theta (C.board c y i) b - theta (C.board a y i) b| < δ := by
    have hv := C.side he y i
    refine ⟨(hv.score b).trans_lt (C.le.trans_lt hp),?_,
      angle_change (C.pos.le.trans C.le) C.precision
        (fun j => (hv.score j).trans C.le) b⟩
    have hv' := (hv.phase b).trans_lt hp
    rw [spin_dist] at hv'
    exact hv'
  rcases h with h | h
  · exact forward h
  dsimp only
  rw [abs_sub_comm,norm_sub_rev,abs_sub_comm (theta _ _)]
  exact forward h

theorem antipode {x x' : C.X} (h : C.G x x' ∨ C.G x' x) (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    ‖(C.P x' y).val + (C.P x y).val‖ < δ := by
  have ht := h.elim (fun hc => C.high hc y hl) (fun hc => C.high_rev hc y hl)
  have hn (p : Spin) : (-p).val = -p.val := rfl
  rw [Subtype.dist_eq,dist_eq_norm,hn,sub_neg_eq_add] at ht
  exact ht

end Katznelson.Paper
end
