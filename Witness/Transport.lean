module
public import Witness.Plan
/-! Replacing a raw initial string by another one, leaving the higher
digits untouched, is a translation on the original odometer. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def jump (j : ℕ) (x : X) (b : ℕ) : ZZ := atTime b * (atTime (C.read j x))⁻¹

theorem zeroed (j : ℕ) (x : X) :
    C.read j (C.R.act (atTime (C.read j x))⁻¹ x) = 0 := by
  let y := C.R.act (atTime (C.read j x))⁻¹ x
  have he : advance C.R (C.read j x) y = x := by
    simpa [advance,y] using undo C.R (atTime (C.read j x))⁻¹ x
  have h := C.rotate j (C.read j x) y
  rw [he] at h
  change C.read j y = 0
  have ha := C.bound j x
  have hb := C.bound j y
  by_cases hl : C.read j y + C.read j x < C.P j
  · rw [Nat.mod_eq_of_lt hl] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : C.P j ≤ C.read j y + C.read j x),
      Nat.mod_eq_of_lt (by omega : C.read j y + C.read j x - C.P j < C.P j)] at h
    omega

theorem edited {j b : ℕ} (hb : b < C.P j) (x : X) :
    C.read j (C.R.act (C.jump j x b) x) = b := by
  rw [jump,C.R.act_mul,Function.comp_apply]
  change C.read j (advance C.R b _) = b
  rw [C.rotate,C.zeroed,Nat.zero_add,Nat.mod_eq_of_lt hb]

theorem untouched {j k b : ℕ} (hb : b < C.P j) (h : j ≤ k) (x : X) :
    C.digit k (C.R.act (C.jump j x b) x) = C.digit k x := by
  let y := C.R.act (atTime (C.read j x))⁻¹ x
  have hy : C.read j y = 0 := C.zeroed _ _
  have he : advance C.R (C.read j x) y = x := by
    simpa [advance,y] using undo C.R (atTime (C.read j x))⁻¹ x
  have h₁ := C.unchanged (x := y) (n := b) (by simpa [hy] using hb) h
  have h₂ := C.unchanged (x := y) (n := C.read j x) (by simpa [hy] using C.bound j x) h
  rw [he] at h₂
  rw [jump,C.R.act_mul,Function.comp_apply]
  exact h₁.trans h₂.symm

theorem extend_jump {j b : ℕ} (hb : b < C.P j) (x : X) :
    C.jump (j+1) x (C.read (j+1) (C.R.act (C.jump j x b) x)) = C.jump j x b := by
  rw [C.split j (C.R.act _ x),C.untouched hb le_rfl x,C.edited hb]
  unfold jump
  rw [C.split j x,atTime_add,atTime_add]
  simp only [mul_inv_rev]
  rw [mul_assoc,← mul_assoc (atTime b),mul_comm (atTime b * _),← mul_assoc,mul_inv_cancel,one_mul]
end Witness.Clock
