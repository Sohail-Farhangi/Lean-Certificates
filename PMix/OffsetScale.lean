module

public import PMix.EscapeMean
public import Mathlib.Order.Filter.AtTopBot.Field

/-! # Choosing the intermediate scale in the nonzero-offset argument (§14)

All constants are independent of the overlap. The selected depth can,
and in general must, depend on the size of its nonzero offset.
-/

@[expose] public section
noncomputable section
open Filter
namespace PMix.Offset

structure Constants where
  d : ℕ
  lo : ℝ
  hi : ℝ
  M : ℝ
  D : ℝ
  κ : ℝ
  L : ℝ
  R : ℝ
  dim : 0 < d
  low : 0 < lo
  bounds : lo ≤ hi
  matrix : 0 < M
  diam : 0 < D
  disp : 0 < κ
  expansion : 1 < L

namespace Constants
variable (P : Constants)

def ε : ℝ := min (P.lo / 4) (P.κ / (4 * P.D))
def δ : ℝ := P.ε / P.L
def c : ℝ := P.lo / (P.d * P.M * P.hi)
def γ : ℝ := P.c * P.κ / (4 * P.hi)

theorem high : 0 < P.hi := P.low.trans_le P.bounds

theorem expansion_pos : 0 < P.L := one_pos.trans P.expansion

theorem eps_pos : 0 < P.ε :=
  lt_min (div_pos P.low (by norm_num)) (div_pos P.disp (mul_pos (by norm_num) P.diam))

theorem delta_pos : 0 < P.δ := div_pos P.eps_pos P.expansion_pos

theorem eps_height : P.ε < P.lo / 2 := by
  apply lt_of_le_of_lt (min_le_left _ _)
  linarith only [P.low]

theorem eps_error : P.D * P.ε < P.κ / 2 := by
  have h := (le_div_iff₀ (mul_pos (show (0:ℝ) < 4 by norm_num) P.diam)).mp
    (show P.ε ≤ P.κ / (4 * P.D) from min_le_right _ _)
  linarith only [h,P.disp]

theorem c_pos : 0 < P.c :=
  div_pos P.low (mul_pos (mul_pos (Nat.cast_pos.mpr P.dim) P.matrix) P.high)

theorem gamma_pos : 0 < P.γ :=
  div_pos (mul_pos P.c_pos P.disp) (mul_pos (by norm_num) P.high)

end Constants

structure Scales (P : Constants) (S : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < S n
  start : S 0 = 1
  step : ∀ n, S (n+1) ≤ P.L * S n
  grows : Tendsto S atTop atTop

variable {P : Constants} {S : ℕ → ℝ} {b : ℝ}

theorem Scales.intermediate (hs : Scales P S) (hb : 0 < |b|) (hsmall : |b| < P.δ) :
    ∃ l : ℕ, 0 < l ∧ P.δ < |S l * b| ∧ |S l * b| ≤ P.ε ∧
      Tendsto (fun k ↦ S k / S l) atTop atTop := by
  classical
  have h₁ : S 1 * |b| ≤ P.ε := by
    have he := hs.step 0
    rw [hs.start, mul_one] at he
    exact (mul_le_mul_of_nonneg_right he hb.le).trans
      (by simpa only [mul_comm] using ((lt_div_iff₀ P.expansion_pos).mp hsmall).le)
  have hbig : ∃ n : ℕ, P.ε < S (n+1) * |b| :=
    (((hs.grows.atTop_mul_const hb).comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop P.ε)).exists
  let l := Nat.find hbig
  have hnext : P.ε < S (l+1) * |b| := Nat.find_spec hbig
  have hpos : 0 < l := Nat.pos_of_ne_zero fun h ↦ by
    rw [h] at hnext
    exact h₁.not_gt hnext
  refine ⟨l,hpos,?_,?_,hs.grows.atTop_div_const (hs.pos l)⟩
  · rw [abs_mul, abs_of_pos (hs.pos l), Constants.δ, div_lt_iff₀ P.expansion_pos]
    exact (hnext.trans_le (mul_le_mul_of_nonneg_right (hs.step l) hb.le)).trans_eq (by ring)
  · rw [abs_mul, abs_of_pos (hs.pos l)]
    have h := Nat.find_min hbig (show l - 1 < l from by omega)
    rw [Nat.sub_add_cancel hpos] at h
    exact le_of_not_gt h

end PMix.Offset
