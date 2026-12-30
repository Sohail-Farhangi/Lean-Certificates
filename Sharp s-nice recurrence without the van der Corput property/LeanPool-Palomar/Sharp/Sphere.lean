module

public import Sharp.Cube
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Coeff

/-! # Krawtchouk polynomials and adjacent degrees -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

open Polynomial

/-- Generating polynomial for degree k. -/
def Kpol (n k : ℕ) : ℝ[X] := (1 - X)^k * (1+X)^(n-k)

/-- Eigenvalue of the normalized distance-d average in degree k. -/
def lam (n d k : ℕ) : ℝ := (Kpol n k).coeff d / n.choose d

def rho (n d : ℕ) : ℝ := 1 - 2 * (d:ℝ) / n

theorem lam_zero {n d : ℕ} (hd : d ≤ n) : lam n d 0 = 1 := by
  have h : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  simp [lam, Kpol, coeff_one_add_X_pow, h]

lemma coeff_deriv_X (P : ℝ[X]) (d : ℕ) :
    (X * derivative P).coeff d = d * P.coeff d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma poly_rec (k m : ℕ) :
    C (↑(k+1+(m+1) : ℕ) : ℝ) * ((1-X)^(k+1) * (1+X)^(m+1)) -
      C 2 * (X * derivative ((1-X)^(k+1) * (1+X)^(m+1))) =
    C (↑(k+1 : ℕ) : ℝ) * ((1-X)^k * (1+X)^(m+2)) +
    C (↑(m+1 : ℕ) : ℝ) * ((1-X)^(k+2) * (1+X)^m) := by
  simp only [derivative_mul, derivative_pow, derivative_sub,
    derivative_one, derivative_X, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    map_add, map_one, map_ofNat]
  ring

theorem lam_one {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    lam n d 1 = rho n d := by
  have he : C (n:ℝ) * Kpol n 0 - C 2 * (X * derivative (Kpol n 0)) =
      C (n:ℝ) * Kpol n 1 := by
    unfold Kpol
    rw [pow_zero, one_mul, Nat.sub_zero, pow_one, derivative_pow,
      derivative_add, derivative_one, zero_add, derivative_X, mul_one]
    have hp : (1+X : ℝ[X])^n = (1+X)^(n-1) * (1+X) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hp, map_ofNat]
    ring
  have hh := congrArg (fun P : ℝ[X] => P.coeff d) he
  simp only [coeff_sub, coeff_C_mul, coeff_deriv_X] at hh
  have h0 := lam_zero hd
  have hnd : 0 < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold lam at h0 ⊢
  unfold rho
  field_simp at h0 ⊢
  nlinarith


theorem lam_rec {n d k : ℕ} (hk : k+2 ≤ n) (hd : d ≤ n) :
    lam n d (k+2) - rho n d * lam n d (k+1) =
      ((k:ℝ)+1) / n * (lam n d (k+2) - lam n d k) := by
  obtain ⟨m,hm⟩ : ∃ m, n = k+1+(m+1) := ⟨n-(k+2),by omega⟩
  subst n
  have hh := congrArg (fun P : ℝ[X] => P.coeff d) (poly_rec k m)
  simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_deriv_X] at hh
  have a : k+1+(m+1)-(k+2) = m := by omega
  have b : k+1+(m+1)-(k+1) = m+1 := by omega
  have c : k+1+(m+1)-k = m+2 := by omega
  have e : (0:ℝ) < ((k+1+(m+1)).choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  unfold lam Kpol rho
  rw [a,b,c]
  field_simp
  push_cast at hh ⊢
  linarith only [hh]

theorem abs_rho_le {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) : |rho n d| ≤ 1 := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : (d:ℝ) ≤ n := by exact_mod_cast hd
  unfold rho
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem lam_low {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (hb : ∀ k ≤ n, |lam n d k| ≤ 1) :
    ∀ k ≤ n, |lam n d k - (rho n d)^k| ≤ (k:ℝ)*(k-1:ℕ)/n := by
  intro k
  induction k with
  | zero => simp [lam_zero hd]
  | succ k ih =>
    intro hk
    cases k with
    | zero => simp [lam_one hn hd]
    | succ k =>
      have eq : lam n d (k+2) - rho n d ^ (k+2) =
          ((k:ℝ)+1) / n * (lam n d (k+2) - lam n d k) +
          rho n d * (lam n d (k+1) - rho n d^(k+1)) := by
        rw [← lam_rec hk hd, pow_succ _ (k+1)]
        ring
      rw [eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)/n), abs_mul]
      have e : |lam n d (k+2) - lam n d k| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hb (k+2) hk, hb k (by omega)])
      refine (add_le_add (mul_le_mul_of_nonneg_left e (by positivity))
        (mul_le_mul (abs_rho_le hn hd) (ih (by omega)) (abs_nonneg _) zero_le_one)).trans ?_
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      apply le_of_eq
      ring

end Sharp
