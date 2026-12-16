module
public import Katznelson.ComplexPhase

/-! The two guard regimes on a vertical edge, including equality at the cutoff. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ} (C : Kit B w β K U δ)

theorem vertical_guard {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    (2 ≤ crest (scores (C.board x y i)) b →
      C.P x z = C.P x y ∧ C.bad x z = false ∧ C.bad x y = false) ∧
    (crest (scores (C.board x y i)) b < 2 →
      theta (C.board x y i) b = π/2 ∧ theta (C.board x z i) b = π/2) ∧
    (C.bad x y = true ∨ C.bad x z = true →
      theta (C.board x y i) b = π/2 ∧ theta (C.board x z i) b = π/2) := by
  have l := C.vertical x h hs
  have hprotect := fun hh => C.protected_step l (crest_two.mp hh)
  refine ⟨hprotect,guard_full l.action,fun hbad => guard_full l.action ?_⟩
  by_contra! hm
  obtain ⟨_,hz,hy⟩ := hprotect hm
  simp [hz,hy] at hbad


theorem vertical_values {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    let f := C.board x y i
    let g := C.board x z i
    let c := ch 1 (root (w i b))
    (∀ j, j ≠ i → C.board x z j = C.board x y j) ∧
    (∀ j, j ≠ b → scores g j = scores f j) ∧
    |scores g b - scores f b| < δ ∧
    (∀ j, |theta g j - theta f j| < δ) ∧
    (∀ j ≤ b, theta g j = theta f j) ∧
    (∀ j < b, phase g j = phase f j) ∧
    ‖phase g b - c * phase f b‖ < δ ∧
    ‖phase f b - c⁻¹ * phase g b‖ < δ ∧
    ∀ j > b, 0 < theta f j ∨ 0 < theta g j → ‖phase g j - phase f j‖ < δ := by
  have l := C.vertical x h hs
  have hp := l.action
  have hd : C.η < δ := (le_max_right _ _).trans_lt C.precision
  exact ⟨l.still,fun j hj => (hp.same j hj).1,(hp.score b).trans_lt hd,
    angle_change (C.pos.le.trans C.le) C.precision hp.score,
    fun _ hj => congrArg Subtype.val (hp.start hj),fun j hj => congrArg (ch 1) (hp.early j hj),
    phase_step hp hd,inverse_step hp hd,fun _ hj => later hp hd hj⟩

end Katznelson.Paper
end
