module
public import Katznelson.Remainder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Chord length is bounded by arc length. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

open Real

theorem chord (x y : ℝ) :
    ‖ch 1 (x:Torus) - ch 1 (y:Torus)‖ ≤ 2*π*|x-y| := by
  have he : ch 1 (x:Torus) =
      ch 1 ((x-y:ℝ):Torus) * ch 1 (y:Torus) := by
    rw [← ch_add',← AddCircle.coe_add,sub_add_cancel]
  rw [he,← sub_one_mul,norm_mul,ch_norm,mul_one,ch,one_smul,
    AddCircle.toCircle_apply_mk,Circle.coe_exp,mul_comm _ Complex.I,div_one]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

def tuning (p s : ℕ) (b : ℤ) : ℤ := round ((p:ℝ)*(b/s))

theorem tuned {p M : ℕ} (hp : M^2 < p) (hM : π ≤ M) (s : ℕ) (b : ℤ) :
    ‖ch (tuning p s b) (root p) - ch b (root s)‖ ≤ 1/(M:ℝ) := by
  have h₀ : (0:ℝ) < M := lt_of_lt_of_le pi_pos hM
  have h : (M:ℝ)^2 < p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := lt_trans (by positivity) h
  have he (u : ℤ) (q : ℕ) : ch u (root q) = ch 1 (((u:ℝ)/q:ℝ):Torus) := by
    rw [ch,ch,one_smul,root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]
  rw [he,he b s]
  apply (chord _ _).trans
  rw [div_sub' hp'.ne',abs_div,abs_of_pos hp',abs_sub_comm,
    ← mul_div_assoc,div_le_div_iff₀ hp' h₀]
  have hs : |(p:ℝ)*(b/s)-(tuning p s b:ℝ)| ≤ 1/2 := abs_sub_round _
  calc
    _ ≤ 2 * π * (1/2) * M := by gcongr
    _ = π * M := by ring
    _ ≤ (M:ℝ) ^ 2 := by rw [sq]; gcongr
    _ ≤ _ := by simpa using h.le

theorem signal_move {p M : ℕ} [NeZero p] (hp : M^2 < p) (hM : π ≤ M) (s : ℕ)
    (b : ℤ) (x : ZMod p) :
    ‖signal (x+(tuning p s b:ZMod p)) - ch b (root s)*signal x‖ ≤ 1/(M:ℝ) := by
  rw [signal_step,← sub_mul,norm_mul,signal_unit,mul_one]
  exact tuned hp hM _ _

end Katznelson.FiniteRotation
end
