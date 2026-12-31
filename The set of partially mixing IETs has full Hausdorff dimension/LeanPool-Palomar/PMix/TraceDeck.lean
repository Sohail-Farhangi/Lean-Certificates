module

public import PMix.SuspensionJump
public import PMix.TraceCatalog

/-! # Ordered crossings and coordinates at a fixed return index -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set PMix.Trace
variable {A : Type*} (R : RoofMap A)

theorem deck_time (x : A) (t : ℝ) (i : ℤ) :
    (R.deck ^ i) (x,t) = translate t ((R.deck ^ i) (x,0)) := by
  simpa [translate] using (R.shift_commute t i (x,0)).symm

theorem exp_mono (x : A) : Monotone (fun t : ℝ ↦ R.exponent (x,t)) := by
  intro s t hst
  by_contra! h
  have hh := R.remains_below (R.exp_spec (x,t)) _ (sub_pos.mpr h)
  rw [← R.deck_add,sub_add_cancel,R.deck_time] at hh
  have hu := (R.exp_spec (x,s)).1
  rw [R.deck_time] at hu
  exact hh.not_ge (hu.trans (add_le_add_right hst _))

end PMix.RoofMap
