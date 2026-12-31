module

public import PMix.SectorMotion

/-! # A strip is a fundamental set for the suspension deck transformation -/
@[expose] public section
noncomputable section
namespace PMix
open Set

structure RoofMap (A : Type*) where
  base : Equiv.Perm A
  roof : A → ℝ
  lower : ℝ
  pos : 0 < lower
  bound : ∀ a, lower ≤ roof a

namespace RoofMap
variable {A : Type*} (R : RoofMap A)

def deck : Equiv.Perm (A × ℝ) where
  toFun p := (R.base p.1,p.2 - R.roof p.1)
  invFun p := (R.base.symm p.1,p.2 + R.roof (R.base.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

def strip := {p : A × ℝ | 0 ≤ p.2 ∧ p.2 < R.roof p.1}

theorem positive (a : A) : 0 < R.roof a := R.pos.trans_le (R.bound a)

theorem deck_add (p : A × ℝ) (a b : ℤ) :
    (R.deck ^ (a+b)) p = (R.deck ^ a) ((R.deck ^ b) p) := by
  rw [zpow_add]
  rfl

theorem deck_succ (p : A × ℝ) (a : ℤ) :
    (R.deck ^ (a+1)) p = R.deck ((R.deck ^ a) p) := by
  rw [add_comm,R.deck_add,zpow_one]

theorem deck_sub (p : A × ℝ) (a : ℤ) :
    (R.deck ^ (a-1)) p = R.deck.symm ((R.deck ^ a) p) := by
  apply R.deck.injective
  rw [← R.deck_succ,sub_add_cancel,Equiv.apply_symm_apply]

theorem decrease (p : A × ℝ) (a : ℤ) :
    ((R.deck ^ (a+1)) p).2 < ((R.deck ^ a) p).2 := by
  rw [R.deck_succ]
  exact sub_lt_self _ (R.positive _)

theorem remains_below {p : A × ℝ} (hp : p ∈ R.strip) (a : ℤ) (ha : 0 < a) :
    ((R.deck ^ a) p).2 < 0 := by
  have ht : StrictAnti (fun b : ℤ ↦ ((R.deck ^ b) p).2) :=
    strictAnti_int_of_succ_lt (R.decrease p)
  exact lt_of_le_of_lt (ht.antitone (show 1 ≤ a by omega))
    (by rw [zpow_one]; exact sub_neg.mpr hp.2)

theorem unique {p : A × ℝ} {a : ℤ} (hp : p ∈ R.strip) (hq : (R.deck ^ a) p ∈ R.strip) :
    a = 0 := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hh := R.remains_below hq (-a) (neg_pos.mpr ha)
    rw [← R.deck_add,neg_add_cancel,zpow_zero] at hh
    exact (not_lt_of_ge hp.1 hh).elim
  · exact ha
  exact (not_lt_of_ge hq.1 (R.remains_below hp _ ha)).elim

theorem unique_index (p : A × ℝ) {a b : ℤ} (ha : (R.deck ^ a) p ∈ R.strip)
    (hb : (R.deck ^ b) p ∈ R.strip) : a = b := by
  apply sub_eq_zero.mp
  exact R.unique hb (by rwa [← R.deck_add,sub_add_cancel])

end RoofMap
end PMix
