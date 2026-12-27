module
public import Revision.WaveSignal

/-! Choosing the short frequency window. The energy loss is O(1/p). -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Real FiniteRotation

theorem short_window {M d : ℕ} (hM : 0 < M) (θ : ℝ) :
    ∃ k : ℤ, loss d M k (θ:Torus) ≤ d * (2 * π * (d / (M:ℝ)))^2 := by
  let k : ℤ := ⌊(M:ℝ)*θ⌋
  refine ⟨k,?_⟩
  rw [show (d:ℝ) * (2 * π * (d / (M:ℝ)))^2 =
      ∑ _i : Fin d, (2 * π * (d / (M:ℝ)))^2 by simp]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have he (u : ℤ) : ch u (root M) = ch 1 (((u:ℝ)/M:ℝ):Torus) := by
    rw [ch,ch,one_smul,root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]
  rw [he]
  apply (chord _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : (i.val:ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
  have h₀ : (0:ℝ) ≤ i.val := by positivity
  have hm : (0:ℝ) < M := by positivity
  have hk : (k:ℝ) ≤ M*θ := Int.floor_le _
  have hk' : (M:ℝ)*θ < k+1 := Int.lt_floor_add_one _
  rw [div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_div_iff_of_pos_right hm,abs_le]
  push_cast
  constructor <;> linarith

theorem small_loss (θ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (p : ℕ) (k : ℤ), 2 ≤ p ∧ loss (2*p) (p*(p+1)) k (θ:Torus) < ε^2 := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max 1 (32 * π^2 / ε^2))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hp
  have h : 2 ≤ p := by exact_mod_cast hp
  obtain ⟨k,hk⟩ := short_window (show 0 < p*(p+1) by positivity) θ (d:=2*p)
  refine ⟨p,k,h,hk.trans_lt ?_⟩
  push_cast
  have he' := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hq
  have hpp : 0 < (p:ℝ) := by positivity
  calc
    2*p * (2*π*(2*p/((p:ℝ)*(p+1))))^2 = 32*π^2 * (p:ℝ) / (p+1)^2 := by field_simp; ring
    _ < ε^2 := by
      rw [div_lt_iff₀ (by positivity)]
      exact (mul_lt_mul_of_pos_right he' hpp).trans (by
        nlinarith [mul_pos hpp (sq_pos_of_pos he),sq_pos_of_pos he])

end Katznelson.CentralShift
end
