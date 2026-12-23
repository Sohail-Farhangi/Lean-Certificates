module
public import Witness.SmallBall
public import Witness.MaskGraph
/-! A telescoping majority estimate valid for every certificate of small cost. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

theorem trace_const (b : Path) (d j : ℕ) :
    traceAt b d (cell d j).val = traceAt b d j := by
  unfold traceAt
  apply sum_congr rfl
  intro i hi
  rw [cell_refine (mem_range.mp hi).le]

def twist {h : ℕ} (x : Word h) (b : Path) (n : ℕ) : ℝ :=
  ∑ j, sign (x j) * sign (traceAt b n j.val)

theorem twist_step {h : ℕ} (x : Word h) (b : Path) (d : ℕ) :
    twist x b (d+1) - twist x b d =
      ∑ i : Cell d, score (fibre h i) x *
        (sign (traceAt b d i.val) * (sign (b d i) - 1)) := by
  unfold twist
  rw [← sum_sub_distrib, ← sum_partition (d := d)]
  apply sum_congr rfl
  intro i _
  unfold score
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_filter.mp hj).2
  have hc := trace_const b d j.val
  rw [hj'] at hc
  rw [show traceAt b (d+1) j.val = traceAt b d j.val + b d (cell d j.val) from sum_range_succ _ _,
    sign_add,hj',hc]
  ring

theorem twist_diff {h : ℕ} {H : ℝ} {x : Word h} (hx : Balanced H x) (b : Path)
    (d : ℕ) (hd : d ≤ h) :
    |twist x b (d+1) - twist x b d| ≤
        2 * H * root h * ∑ i : Cell d, charge (b d i) d := by
  rw [twist_step,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_sign,one_mul]
  rcases bit_cases (b d i) with e|e
  · simp [charge,e]
  · rw [e,sign_one,show |(-1:ℝ)-1| = 2 by norm_num,show charge 1 d = price d by simp [charge]]
    linarith [hx d hd i]

theorem twist_bound {h : ℕ} {H : ℝ} {x : Word h} (hx : Balanced H x) (b : Path)
    {n : ℕ} (hn : n ≤ h+1) :
    |twist x b n - score univ x| ≤ 2 * H * root h * cost b n := by
  induction n with
  | zero => simp [twist,traceAt,score,cost]
  | succ n ih =>
    have ht := (abs_sub_le (twist x b (n+1)) (twist x b n) (score univ x)).trans
      (add_le_add (twist_diff hx b n (by omega)) (ih (by omega)))
    unfold cost at *
    rw [sum_range_succ,mul_add,add_comm (2 * H * root h * _)]
    exact ht

def majorityBit {h : ℕ} (x : Word h) : Bit := if score univ x ≥ 0 then 0 else 1

theorem score_flip {h : ℕ} {a : ℝ} (ha : 0 < a) {x y : Word h}
    (hx : a*root h < |score univ x|)
    (he : |score univ x + score univ y| ≤ a*root h) :
    majorityBit y = majorityBit x + 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have := mul_pos ha (root_pos h)
  unfold majorityBit
  by_cases hz : score univ x ≥ 0
  · rw [abs_of_nonneg hz] at hx
    rw [ite_eq_left hz,ite_eq_right (show ¬ score univ y ≥ 0 by linarith),zero_add]
  · rw [abs_of_neg (by linarith)] at hx
    rw [ite_eq_right hz,ite_eq_left (show score univ y ≥ 0 by linarith)]
    decide

theorem certified_flip {h : ℕ} {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    {x y : Word h} (hx : x ∈ sound h a H)
    (b : Path) (hc : cost b (h+1) ≤ a/(2*H))
    (he : ∀ j : Cell h, y j = x j + traceAt b (h+1) j.val + 1) :
    majorityBit y = majorityBit x + 1 := by
  obtain ⟨hl,hb⟩ := sound_spec hx
  have hy : score univ y = -twist x b (h+1) := by
    unfold score twist
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp [he,sign_add]
  refine score_flip ha hl ?_
  rw [hy, ← sub_eq_add_neg,abs_sub_comm]
  apply (twist_bound hb b le_rfl).trans
  have hh := (le_div_iff₀ (by positivity : 0 < 2*H)).mp hc
  have hg := mul_le_mul_of_nonneg_right hh (root_pos h).le
  linarith
end Witness
