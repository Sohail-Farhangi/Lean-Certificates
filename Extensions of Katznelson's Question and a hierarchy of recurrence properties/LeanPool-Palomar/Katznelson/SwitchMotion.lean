module
public import Katznelson.SwitchRare

/-! End-to-end directed tests, the reverse high test, and exact protection by any earlier status at least two. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

theorem side {x x' : C.X} (h : C.G x x') (y : C.MasksAt) (i : I) :
    Slide C.E.s C.ε C.η (C.board x y i) (C.board x' y i) :=
  (C.data i).slide _ _ h _

theorem horizontal {x x' : C.X} (h : C.G x x') (y : C.MasksAt) (i : I) (b : Fin (B i)) :
    dist (port (C.board x' y i) b) (port (C.board x y i) b) < δ :=
  ((C.side h y i).close C.pos.le b).trans_lt
    ((max_le_max (mul_le_mul_of_nonneg_left C.le (by positivity : 0 ≤ π/2)) le_rfl).trans_lt
      C.precision)

theorem high {x x' : C.X} (h : C.G x x') (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    dist (C.P x' y) (-C.P x y) < δ := by
  have hp : 0 < δ := lt_trans (C.pos.trans_le C.le)
    ((le_max_right _ _).trans_lt C.precision)
  exact (spins C.E C.pos.le C.half C.gain C.paid (C.side h y) hl).trans_lt (by linarith)

theorem high_rev {x x' : C.X} (h : C.G x' x) (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    dist (C.P x' y) (-C.P x y) < δ := by
  have ht := C.high h y hl.symm
  rw [Subtype.dist_eq] at ht ⊢
  have hn (a : Spin) : (-a).val = -a.val := rfl
  simpa only [hn,neg_neg] using
    (show dist (-(-C.P x' y).val) (-(C.P x y).val) < δ by rw [dist_neg_neg,dist_comm]; exact ht)

theorem vertical {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    Lift i b (w i b) C.η (C.board x y) (C.board x z) := by
  constructor
  · intro j hj
    simp only [board,hs j hj]
  unfold board
  rw [h]
  exact (C.data i).push x (y i) b v

theorem protected_step {i : I} {b : Fin (B i)} {x : C.X} {y z : C.MasksAt}
    (h : Lift i b (w i b) C.η (C.board x y) (C.board x z))
    (h2 : ∃ j < b, 2 ≤ scores (C.board x y i) j) :
    C.P x z = C.P x y ∧ C.bad x z = false ∧ C.bad x y = false := by
  obtain ⟨hb,he⟩ := h.erase h2
  obtain ⟨j,hj,hp⟩ := h2
  exact ⟨by rw [P,P,head,head,hb,he],light_off (hp.trans (h.action.same j hj.ne).1.ge),
    light_off hp⟩

end Kit

end Katznelson.Switches
end
