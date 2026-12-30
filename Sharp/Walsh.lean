module

public import Sharp.Cube
public import Mathlib.Algebra.BigOperators.Field

/-! # Walsh analysis on the Boolean cube -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def sgn (a : Bit) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : Bit) : sgn (a+b) = sgn a * sgn b := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;> simp

theorem abs_sgn (a : Bit) : |sgn a| = 1 := by
  rcases cases_bit a with rfl|rfl <;> simp

def wal (s x : Cube n) := ∏ i, sgn (s i * x i)

theorem wal_comm (s x : Cube n) : wal s x = wal x s := by
  simp only [wal, mul_comm]

@[simp] theorem wal_zero (s : Cube n) : wal s 0 = 1 := by simp [wal]
@[simp] theorem zero_wal (s : Cube n) : wal 0 s = 1 := by simp [wal]

theorem wal_add (s x y : Cube n) : wal s (x+y) = wal s x * wal s y := by
  simp only [wal, Pi.add_apply, mul_add, sgn_add, prod_mul_distrib]

theorem wal_abs (s x : Cube n) : |wal s x| = 1 := by
  simp [wal, abs_prod, abs_sgn]

theorem cube_prod_sum (x : Cube n) (f : Bit → Bit → ℝ) :
    ∑ z : Cube n, ∏ i, f (x i) (z i) = ∏ i, (f (x i) 0 + f (x i) 1) := by
  rw [← Fintype.prod_sum (fun i b => f (x i) b)]
  simp only [sum_bit]


theorem wal_sum (s : Cube n) :
    ∑ z : Cube n, wal s z = if s = 0 then (2 : ℝ)^n else 0 := by
  rw [show (∑ z, wal s z) = ∏ i, (sgn (s i * 0) + sgn (s i * 1)) from
    cube_prod_sum s (fun i b => sgn (i*b))]
  split
  · subst s
    simp [one_add_one_eq_two]
  next h =>
    have h' : ∃ i, s i ≠ 0 := by
      by_contra! e
      exact h (funext e)
    obtain ⟨i, hi⟩ := h'
    apply prod_eq_zero (mem_univ i)
    simp [(cases_bit _).resolve_left hi]

theorem wal_orth (x y : Cube n) :
    ∑ s, wal s x * wal s y = if x = y then (2 : ℝ)^n else 0 := by
  have h : x+y = 0 ↔ x = y := by
    constructor
    · intro e
      have h' := congrArg (· + y) e
      simpa [add_assoc] using h'
    · rintro rfl
      simp
  simp_rw [← wal_add, fun s => wal_comm s (x+y)]
  simp only [wal_sum, h]

def coeff (f : Cube n → ℝ) (s : Cube n) := dot f (wal s)

theorem inversion (f : Cube n → ℝ) (x : Cube n) :
    ∑ s, coeff f s * wal s x = f x := by
  simp only [coeff, dot, avg, div_mul_eq_mul_div, sum_mul, sum_div, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, wal_orth]
  simp [mul_ite]

theorem dot_expand (f g : Cube n → ℝ) :
    dot f g = ∑ s, coeff f s * coeff g s := by
  calc
    _ = (∑ x, (∑ s, coeff f s * wal s x) * g x) / 2^n := by
      simp only [inversion, dot, avg]
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp only [coeff, dot, avg, sum_div, ← mul_div_assoc, mul_sum, sum_mul,
        div_mul_eq_mul_div]
      simp only [mul_comm, mul_left_comm, mul_assoc]


theorem parseval_cube (f : Cube n → ℝ) : dot f f = ∑ s, (coeff f s)^2 := by
  simp only [dot_expand f f, sq]

def conv (w f : Cube n → ℝ) (x : Cube n) : ℝ := ∑ z, w z * f (x+z)

theorem conv_coeff (w f : Cube n → ℝ) (s : Cube n) :
    coeff (conv w f) s = (∑ z, w z * wal s z) * coeff f s := by
  have h (z : Cube n) :
      (∑ x, w z * f (x+z) * wal s x) = w z * wal s z * ∑ x, f x * wal s x := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
    intro x
    change _ = w z * wal s z * (f (x+z) * wal s (x+z))
    have hsq : wal s z * wal s z = 1 := by rw [← wal_add, cube_double, wal_zero]
    rw [wal_add]
    linear_combination -w z * f (x+z) * wal s x * hsq
  simp only [coeff, dot, avg, conv, sum_mul]
  rw [sum_comm]
  simp_rw [h]
  rw [← sum_mul, mul_div_assoc, sum_mul]

end Sharp
