module

public import PMix.Pile
public import PMix.CheckpointCosts

/-! # Virtual endpoints and the two local estimates for a fixed pattern -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree Finset
open scoped Classical Matrix
namespace PMix.Window.Check

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Dictionary ι} {A : ι → Square k}
  {δ : ℝ} {Q : Frame P A δ} (E : Check Q)
  {w u : List ι} {i j : ℕ}

def hit (w : List ι) : ℝ := if ∃ t, E.fit w t then 1 else 0

def value (i : ℕ) (w : List ι) :=
  if i = 0 then 1 else if i = E.N then E.hit w else E.pile w

theorem retained_value (hi : E.retained i) :
    E.value i = E.pile := by
  funext w
  simp only [value,hi.1.ne',hi.2.1.ne,ite_false]

theorem value_start (hj : 0 < j) (hl : j ≤ E.N) (hr : j ∉ E.J)
    (hw : w.length = Q.m*j) : E.value j w ≤ Real.exp (Q.C*j) := by
  rcases hl.eq_or_lt with he|he
  · rw [value,ite_eq_right hj.ne',ite_eq_left he,hit]
    have hp := Real.one_le_exp (mul_nonneg Q.C_nonneg (Nat.cast_nonneg j))
    split <;> first | exact hp | exact zero_le_one.trans hp
  · have hh : E.retained j := ⟨hj,he,hr⟩
    rw [E.retained_value hh]
    exact E.pile_start hh hw

theorem value_gap (hij : i < j) (hl : j ≤ E.N) (hi : i ∉ E.J) (hj : j ∉ E.J)
    (hw : w.length = Q.m*i) (hu : u.length = Q.m*(j-i)) :
    E.value j (w ++ u) ≤ E.value i w * Real.exp (Q.C*(j-i:ℕ)) := by
  by_cases h : i = 0
  · subst i
    rw [show E.value 0 w = 1 by simp [value],one_mul,Nat.sub_zero]
    exact E.value_start hij hl hj (by simp [hw,hu])
  have hr : E.retained i := ⟨Nat.pos_of_ne_zero h,hij.trans_le hl,hi⟩
  rw [E.retained_value hr]
  rcases hl.eq_or_lt with he|he
  · rw [value,ite_eq_right (Nat.zero_le i |>.trans_lt hij).ne',ite_eq_left he,hit]
    refine le_trans ?_ (le_mul_of_one_le_right (E.pile_nonneg w)
      (Real.one_le_exp (mul_nonneg Q.C_nonneg (Nat.cast_nonneg _))))
    split
    · rename_i hh
      obtain ⟨t,ht⟩ := hh
      exact E.fit_one hr hw (E.earlier ht)
    · exact E.pile_nonneg _
  · rw [E.retained_value (i := j) ⟨(Nat.zero_le i).trans_lt hij,he,hj⟩]
    exact E.pile_gap hr hw (Nat.sub_pos_of_lt hij) hu

end PMix.Window.Check
