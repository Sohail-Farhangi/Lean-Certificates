module

public import PMix.RauzyCuts
public import PMix.Gain

/-! # The translations transform by the transpose visitation matrix -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α} {e : Arrow α}
  {x y : α → ℝ} {l : List (Arrow α)}

def Rows.jump (p : Rows α) (x : α → ℝ) (i : α) :=
  position p.bottom x i - position p.top x i

theorem Cuts.jump (h : Cuts p q e x y) :
    q.jump y = p.jump x ᵥ* e.matrix ℝ := by
  rw [gain_matrix]
  funext i
  by_cases he : i = e.loser
  · subst i
    rw [gain_self]
    have hw := h.win e.loser
    have he := h.moved
    have ht := h.win_tail
    have hl := h.lose_tail
    unfold Rows.jump
    cases hs : e.side <;>
      simp only [hs,Rows.winning,Rows.losing] at hw he ht hl <;> linarith only [hw,he,ht,hl]
  · rw [gain_other _ _ he]
    have hw := h.win i
    have hl := h.lose i he
    unfold Rows.jump
    cases hs : e.side <;>
      simp only [hs,Rows.winning,Rows.losing] at hw hl <;> rw [hw,hl]

theorem Walk.jump (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) :
    q.jump y = p.jump x ᵥ* product ℝ l := by
  induction h generalizing x with
  | nil =>
    rw [hw.2]
    simp [product]
  | @cons p q r e l he _ ih =>
    obtain ⟨z,hz,ht⟩ := hw
    rw [ih (he.valid hp) ht,(he.cuts hp hz).jump,vecMul_vecMul]
    rfl

end PMix.Rauzy
