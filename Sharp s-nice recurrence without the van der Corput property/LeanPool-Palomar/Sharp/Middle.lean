module

public import Sharp.Sphere

/-! # A coefficient estimate for the middle degrees -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

open Polynomial

theorem choose_term_le (n d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (n.choose d:ℝ) * t^d ≤ (1+t)^n := by
  rw [add_comm, add_pow]
  by_cases hd : d ≤ n
  · have h := Finset.single_le_sum (f := fun j => t^j * (1:ℝ)^(n-j) * n.choose j)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hd))
    simpa only [one_pow, mul_one, mul_comm] using h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => by positivity

theorem Kpol_step {n k : ℕ} (hk : 2*(k+1) ≤ n) :
    Kpol n (k+1) = Kpol (n-2) k - X^2 * Kpol (n-2) k := by
  unfold Kpol
  rw [show n-(k+1) = n-2-k+1 by omega, pow_succ, pow_succ]
  ring


theorem coeff_bound {n k : ℕ} (hk : 2*k ≤ n) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(Kpol n k).coeff d| * t^d ≤ (1+t^2)^k * (1+t)^(n-2*k) := by
  induction k generalizing n d with
  | zero =>
    simp only [Kpol, pow_zero, one_mul, Nat.sub_zero, Nat.mul_zero, coeff_one_add_X_pow,
      Nat.abs_cast]
    exact choose_term_le n d ht
  | succ k ih =>
    have hk' : 2*k ≤ n-2 := by omega
    have b := ih hk' d
    have h2 : |(X^2 * Kpol (n-2) k).coeff d| * t^d ≤
        (1+t^2)^k * (1+t)^(n-2-2*k) * t^2 := by
      rw [coeff_X_pow_mul']
      split
      next hd =>
        rw [show t^d = t^(d-2)*t^2 by rw [← pow_add, Nat.sub_add_cancel hd],
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih hk' (d-2)) (sq_nonneg _)
      next => simp only [abs_zero,zero_mul]; positivity
    rw [Kpol_step hk, coeff_sub]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg ht d)).trans ?_
    rw [add_mul, show n-2*k.succ = n-2-2*k by omega, pow_succ]
    exact (add_le_add b h2).trans (by apply le_of_eq; ring)


theorem binomial_mode {n d : ℕ} (hd : d < n) {t : ℝ} (ht : 0 ≤ t)
    (he : t * (n-d : ℝ) = d) :
    (1+t)^n ≤ ((n:ℝ)+1) * ((n.choose d:ℝ) * t^d) := by
  let a := fun j => (n.choose j:ℝ) * t^j
  have hn : (d:ℝ) < n := by exact_mod_cast hd
  have hrec (j : ℕ) (hj : j ≤ n) : a (j+1) * ((j:ℝ)+1) = a j * (((n:ℝ)-j)*t) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hj] at e
    dsimp only [a]
    rw [pow_succ]
    linear_combination t^j * t * e
  have hle (j : ℕ) (hj : j ≤ d) : a j ≤ a d := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+1)
      rw [hrec j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by unfold a; positivity)
      have e : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
      nlinarith
  have hge (j : ℕ) (hj : d ≤ j) (hjn : j ≤ n) : a j ≤ a d := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+1)
      rw [hrec j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by unfold a; positivity)
      have e : (d:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
  rw [add_comm, add_pow]
  calc
    _ ≤ ∑ _ ∈ range (n+1), a d := by
      apply sum_le_sum
      intro i hi
      rw [one_pow, mul_one, mul_comm]
      rcases le_total i d with h|h
      · exact hle i h
      · exact hge i h (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp [a]


def qRate (n d : ℕ) : ℝ := ((d:ℝ)/n)^2 + (1-d/(n:ℝ))^2

theorem qRate_nn (n d : ℕ) : 0 ≤ qRate n d := by unfold qRate; positivity

theorem lam_half {n d k : ℕ} (hd : 0 < d) (hdn : d < n) (hk : 2*k ≤ n) :
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ k := by
  have hn : (d:ℝ) < n := by exact_mod_cast hdn
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hnp : (0:ℝ) < n := hp.trans hn
  have hsub : (0:ℝ) < n-d := sub_pos.mpr hn
  let t : ℝ := d / ((n:ℝ)-d)
  have ht : 0 < t := div_pos hp hsub
  have he : t*((n:ℝ)-d) = d := div_mul_cancel₀ _ hsub.ne'
  have hq : 1+t^2 = qRate n d * (1+t)^2 := by
    unfold qRate t
    field_simp
    ring
  have hm : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn.le
  rw [lam, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  apply le_of_mul_le_mul_right _ (pow_pos ht d)
  refine (coeff_bound hk d ht.le).trans ?_
  rw [hq, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  refine (mul_le_mul_of_nonneg_left (binomial_mode hdn ht.le he)
    (pow_nonneg (qRate_nn n d) _)).trans ?_
  apply le_of_eq
  ring

end Sharp
