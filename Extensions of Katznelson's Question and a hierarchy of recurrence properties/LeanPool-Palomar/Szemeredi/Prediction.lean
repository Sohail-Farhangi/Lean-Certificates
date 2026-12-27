module
public import Szemeredi.Support

/-!
# The low-complexity prediction bound

For the punctured-array argument we use a finite binary prediction bound
in place of Shannon entropy. At round n, a deterministic predictor uses
only the preceding n symbols. Its number of mistakes is at most four
times the sum of the best codeword's error count and its code length.
-/

@[expose] public section
noncomputable section

namespace Szemeredi.Seeds

open Finset

variable {ι : Type*} [Fintype ι] (E : ι → ℕ → Bool)

def misses (a b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if a j = b j then 0 else 1

def weight (x : ℕ → Bool) (n : ℕ) (i : ι) : ℝ :=
  (1/2 : ℝ) ^ misses (E i) x n

def total (x : ℕ → Bool) (n : ℕ) : ℝ := ∑ i, weight E x n i

def ballot (x : ℕ → Bool) (n : ℕ) (b : Bool) : ℝ :=
  ∑ i, if E i n = b then weight E x n i else 0

def forecast (x : ℕ → Bool) (n : ℕ) : Bool :=
  decide (total E x n ≤ 2 * ballot E x n true)

theorem forecast_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ j < n, x j = y j) :
    forecast E x n = forecast E y n := by
  have hw : weight E x n = weight E y n := by
    funext i
    unfold weight misses
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
  unfold forecast total ballot
  rw [hw]

private theorem ballot_le (x : ℕ → Bool) (n : ℕ) :
    ballot E x n (x n) ≤ total E x n := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · unfold weight; positivity

private theorem ballot_sum (x : ℕ → Bool) (n : ℕ) :
    ballot E x n true + ballot E x n false = total E x n := by
  unfold ballot total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases E i n <;> simp

private theorem total_succ (x : ℕ → Bool) (n : ℕ) :
    total E x (n+1) = (1/2 : ℝ) * (total E x n + ballot E x n (x n)) := by
  unfold total ballot
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold weight misses
  rw [sum_range_succ, pow_add]
  by_cases h : E i n = x n <;> simp [h] <;> ring

private theorem total_decay (x : ℕ → Bool) (n : ℕ) :
    total E x n ≤ (Fintype.card ι : ℝ) * (3/4 : ℝ) ^ misses (forecast E x) x n := by
  induction n with
  | zero => simp [misses, total, weight]
  | succ n ih =>
    rw [total_succ, misses, sum_range_succ, pow_add, ← mul_assoc]
    change _ ≤ (Fintype.card ι : ℝ) * (3/4 : ℝ) ^ misses (forecast E x) x n *
      (3/4) ^ (if forecast E x n = x n then 0 else 1 : ℕ)
    split
    · rw [pow_zero, mul_one]
      linarith [ballot_le E x n]
    · rename_i h
      rw [pow_one]
      have hs : 2 * ballot E x n (x n) ≤ total E x n := by
        cases he : x n
        · rw [he] at h
          simp only [forecast, decide_eq_false_iff_not, not_not] at h
          linarith [ballot_sum E x n]
        · rw [he] at h
          simp only [forecast, decide_eq_true_eq, not_le] at h
          exact h.le
      linarith

theorem misses_bound (L : ℕ) (hc : Fintype.card ι ≤ 2 ^ L)
    (x : ℕ → Bool) (n : ℕ) (i : ι) :
    misses (forecast E x) x n ≤ 4 * (L + misses (E i) x n) := by
  let r := misses (E i) x n
  by_contra! h
  have ha : (1/2 : ℝ) ^ r ≤ total E x n :=
    single_le_sum (f := weight E x n) (fun j _ => by unfold weight; positivity) (mem_univ i)
  have hb : (3/4 : ℝ) ^ misses (forecast E x) x n < (1/2 : ℝ) ^ (L+r) := by
    refine lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hc' : (Fintype.card ι : ℝ) ≤ 2 ^ L := by exact_mod_cast hc
  apply (ha.trans (total_decay E x n)).not_gt
  calc
    _ ≤ (2 : ℝ) ^ L * (3/4 : ℝ) ^ misses (forecast E x) x n :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ < (2 : ℝ) ^ L * (1/2 : ℝ) ^ (L+r) := mul_lt_mul_of_pos_left hb (by positivity)
    _ = (1/2 : ℝ) ^ r := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

end Szemeredi.Seeds
