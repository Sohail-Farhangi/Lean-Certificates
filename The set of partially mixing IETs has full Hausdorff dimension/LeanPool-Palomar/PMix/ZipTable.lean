module

public import PMix.ZipChart

/-! # The winning and losing cuts in a single side -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}


/-- Relations common to both winning sides. An oriented cut table
records the winning row first, independent of which row is on top. -/
structure Table (w l : α) (U V U' V' X Y : α → ℝ) : Prop where
  win : ∀ i, U' i = U i
  lose : ∀ i, i ≠ l → V' i = V i
  adj : U w + Y w = V l
  moved : V' l = V w + Y w
  len : Y w + X l = X w
  other : ∀ i, i ≠ w → Y i = X i

variable [Fintype α]

theorem table (cs : Cuts p q e x y) (sx : Subtract e x y) :
    Table e.winner e.loser (position (p.winning e.side) x)
      (position (p.losing e.side) x) (position (q.winning e.side) y)
      (position (q.losing e.side) y) x y :=
  ⟨cs.win,cs.lose,cs.win_tail.trans cs.lose_tail.symm,cs.moved,
    by rw [sx.1,sub_add_cancel],sx.2⟩

end PMix.Zip
