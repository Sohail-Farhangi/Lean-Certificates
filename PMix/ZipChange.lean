module

public import PMix.ZipStep

/-! # Iteration of the chart transport along a labelled walk -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}


variable [Fintype α]
variable {l : List (Arrow α)}

omit [Fintype α] [DecidableEq α] in
theorem width_mono (hw : Widths l x y) : y ≤ x := by
  induction l generalizing x with
  | nil => exact hw.2.ge
  | cons e l ih =>
    obtain ⟨z,hz,hf⟩ := hw
    apply le_trans (ih hf)
    intro i
    by_cases hi : i = e.winner
    · rw [hi,hz.2.2.1]
      exact sub_le_self _ (hz.1 _).le
    exact (hz.2.2.2 _ hi).le

theorem change_roof (ht : Step p e q) (hp : p.Valid) (ha : Subtract e a b) :
    roof q b = roof p a ᵥ* e.matrix ℝ := by
  have he (p : Rows α) (a : α → ℝ) : roof p a = -p.jump a := by
    ext i
    simp [roof,L,R,Rows.jump]
  rw [he,he,(ht.signed_cuts hp ha).jump,Matrix.neg_vecMul]

omit [Fintype α] [DecidableEq α] in
theorem signed_next (e : Arrow α) (a : α → ℝ) : ∃ b, Subtract e a b := by
  classical
  exact ⟨fun i ↦ if i = e.winner then a i - a e.loser else a i,
    ite_eq_left rfl,fun _ hi ↦ ite_eq_right hi⟩

end PMix.Zip
