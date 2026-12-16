module
public import Katznelson.ProbeAverage
public import Katznelson.GateTurn
public import Katznelson.Signal

/-! The high address is a grid of cyclic groups; half-turns supply the simultaneous perturbations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ}

abbrev Axis (r m : ℕ) := Fin r × Point m
abbrev Grid (q : Axis r m → ℕ) := ∀ i, ZMod (q i)

def array {q : Axis r m → ℕ} (x : Grid q) (t : Fin r) : ℂ :=
  ∑ j, signal (x (t,j))

def flip (q : Axis r m → ℕ) (b : Bits (Fin r) m) : Grid q :=
  fun i => if b i then (tuning (q i) 2 1 : ZMod (q i)) else 0

def gap {p : ℕ} (u : ZMod p) := signal (u + (tuning p 2 1 : ZMod p)) - signal u

theorem gap_norm {p : ℕ} [NeZero p] (hp : M^2 < p) (hM : Real.pi ≤ M) (u : ZMod p) :
    1 ≤ ‖gap u‖ := by
  have h := signal_move hp hM 2 1 u
  rw [Palette.half,neg_one_mul] at h
  have he : 1 ≤ (M:ℝ) := by
    have hpos : 0 < M := by exact_mod_cast lt_of_lt_of_le Real.pi_pos hM
    exact_mod_cast hpos
  have hf := h.trans (div_le_self (by norm_num) he)
  have hh := norm_sub_le (signal (u+(tuning p 2 1:ZMod p)) - -signal u) (gap u)
  have hx : (signal (u+(tuning p 2 1:ZMod p)) - -signal u) - gap u = 2 * signal u := by
    unfold gap
    ring
  rw [hx,norm_mul,signal_unit,Complex.norm_ofNat] at hh
  linarith

theorem perturbed {q : Axis r m → ℕ} (x : Grid q) (b : Bits (Fin r) m) (t : Fin r) :
    array (x + flip q b) t =
      ∑ j, (signal (x (t,j)) + if b (t,j) then gap (x (t,j)) else 0) := by
  apply sum_congr rfl
  intro j _
  simp only [Pi.add_apply,flip,gap]
  split <;> simp

end Katznelson.Probes
end
