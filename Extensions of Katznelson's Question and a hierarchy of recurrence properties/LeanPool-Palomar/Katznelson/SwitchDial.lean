module
public import Katznelson.SwitchFixed

/-! A cyclic phase register, its real representative, and the distance in the quaternion metric. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

open scoped Quaternion
variable {p M : ℕ}

def turn (z : ZMod p) := z.val • root p
def amount (z : ZMod p) : ℝ := z.val / (p:ℝ)

theorem amount_unit [NeZero p] (z : ZMod p) : |amount z| ≤ 1 := by
  unfold amount
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast z.val_lt.le) (by positivity)

theorem amount_turn (z : ZMod p) : ((amount z):Torus) = turn z := by
  rw [turn,root,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div]
  rfl

theorem turn_add [NeZero p] (x y : ZMod p) : turn (x+y) = turn x + turn y := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have h : ch 1 (turn (x+y)) = ch 1 (turn x + turn y) := by
    rw [ch_add']
    exact sig_add x y
  simpa [ch] using h

theorem spin_dist (a b : Torus) : dist (rot a) (rot b) = ‖ch 1 a - ch 1 b‖ := by
  rw [Subtype.dist_eq,dist_eq_norm]
  have h : (rot a).val - (rot b).val = joinQ (ch 1 a - ch 1 b) 0 := by
    ext <;> simp [joinQ,rot,ch]
  rw [h]
  have he := joinQ_norm (ch 1 a - ch 1 b) 0
  rw [norm_zero,zero_pow (by decide),add_zero] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem dial [NeZero p] (hp : M^2 < p) (hm : Real.pi ≤ M) (s : ℕ) :
    dist (rot (turn (tuning p s 1 : ZMod p))) (twist s 1) ≤ 1/(M:ℝ) := by
  rw [twist_one,spin_dist]
  change ‖FiniteRotation.signal _ - ch 1 (root s)‖ ≤ _
  rw [sig_int]
  exact tuned hp hm _ _

end Katznelson.Switches
end
