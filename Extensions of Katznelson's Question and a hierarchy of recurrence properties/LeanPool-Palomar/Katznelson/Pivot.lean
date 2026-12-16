module
public import Katznelson.Phase

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

def pivot (B : ℕ) (x : ℝ) (b : Label) : ℤ :=
  (if b.2 then (B:ℤ) else 0) - pick (2*B) x b

theorem pivot_small {B : ℕ} (hB : 0 < B) (x : ℝ) (b : Label) :
    |pivot B x b| ≤ (B:ℤ)+2 := by
  have hp : (0:ℝ) < ↑(2*B:ℕ) := by positivity
  have hh := mul_le_mul_of_nonneg_left
    (abs_sub_round (x / (↑(2*B:ℕ):ℝ) - bias b.2)) hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hh
  have he := abs_le.mp hh
  have hf := abs_le.mp (slot_error x b.1)
  have hn : |(pivot B x b:ℝ)| ≤ (B:ℝ)+2 := by
    unfold pivot pick
    push_cast
    rw [abs_le]
    unfold slot at hf ⊢
    rcases b with ⟨a,b⟩
    cases b <;> norm_num [bias] at he hf ⊢ <;> constructor <;> linarith
  exact_mod_cast hn

theorem pivot_shift {B : ℕ} {ρ : ℝ} (S : Scale ρ) (hP : S.P = 2*B) {x y : ℝ}
    {e : ℤ} (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e)
    {b : Label} (hx : 0 < mask S.P x b) (hy : 0 < mask S.P y b) :
    pivot B y b = pivot B x b - e := by
  unfold pivot
  rw [← hP,S.adjust he h hx hy]
  ring

end Katznelson.FiniteRotation
end
