module
public import Katznelson.Moduli

/-! Concrete lifts of increments, with the winding number left visible. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {p : ℕ} [NeZero p]

theorem lift_step {x y : ZMod p} {e : ℤ} (h : y = x + (e : ZMod p)) :
    ∃ j : ℤ, (y.val : ℤ) - x.val = j*p + e := by
  have he : (((x.val:ℤ) + e : ℤ) : ZMod p) = ((y.val:ℤ) : ZMod p) := by
    push_cast
    simpa using h.symm
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact ⟨j,by rw [mul_comm j]; omega⟩

def signal (x : ZMod p) := ch 1 (x.val • root p)

theorem signal_step (x : ZMod p) (e : ℤ) :
    signal (x+(e : ZMod p)) = ch e (root p) * signal x := by
  obtain ⟨j,hj⟩ := lift_step (x := x) (e := e) rfl
  have he := sub_eq_iff_eq_add.mp hj
  have hu : (x+(e : ZMod p)).val • root p = e • root p + x.val • root p := by
    rw [← natCast_zsmul,he,add_smul,add_smul,mul_smul,natCast_zsmul,
      root_order (NeZero.pos _),smul_zero,zero_add,natCast_zsmul]
  rw [signal,hu,ch_add',signal]
  simp [ch]

omit [NeZero p] in
theorem signal_unit (x : ZMod p) : ‖signal x‖ = 1 := ch_norm _ _

end Katznelson.FiniteRotation
end
