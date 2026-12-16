module
public import Katznelson.Tempo
public import Katznelson.Terminal

/-! Hopf map with the left scalar convention. Its coordinates are
those of the imaginary quaternion q⁻¹ j q. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

open scoped Quaternion

def proj (a b c d : ℝ) : Vec := ![2*(a*d+b*c),a^2+c^2-d^2-b^2,2*(c*d-a*b)]

def hopf (q : Spin) : Vec := proj q.val.re q.val.imI q.val.imJ q.val.imK

theorem hopf_unit (q : Spin) : UnitVec (hopf q) := by
  have he := Quaternion.normSq_eq_norm_mul_self q.val
  rw [Quaternion.normSq_def',Spin.norm,one_mul] at he
  unfold UnitVec hopf proj
  norm_num [Matrix.vecHead,Matrix.vecTail]
  conv_rhs => rw [← one_pow 2 (M := ℝ),← he]
  ring

theorem hopf_cont : Continuous hopf := by
  have ha := Quaternion.continuous_re.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hb := Quaternion.continuous_imI.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hc := Quaternion.continuous_imJ.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hd := Quaternion.continuous_imK.comp (continuous_subtype_val (p := (· ∈ Spin)))
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul ((ha.mul hd).add (hb.mul hc))
  · exact (((ha.pow 2).add (hc.pow 2)).sub (hd.pow 2)).sub (hb.pow 2)
  exact continuous_const.mul ((hc.mul hd).sub (ha.mul hb))

theorem quarter : ch 1 (root 4) = Complex.I := by
  rw [ch,one_smul,root,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have he : 2 * Real.pi / (1:ℝ) * (1/(↑(4:ℕ):ℝ)) = Real.pi/2 := by norm_num; ring
  rw [he]
  simp

theorem hopf_turn (q : Spin) : hopf (rot (root 4)*q) = -hopf q := by
  unfold hopf
  rw [rot_join,quarter]
  funext i
  fin_cases i <;> simp [proj,joinQ,z,w] <;> ring

end Katznelson.Tower
end
