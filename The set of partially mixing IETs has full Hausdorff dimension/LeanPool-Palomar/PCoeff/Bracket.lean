module

public import PCoeff.Squeeze

/-! # A two-sided subadditive bound, by common multiples -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Real

/-- The lower sum is supermultiplicative. The upper sum already includes
the distortion constant and is submultiplicative. -/
structure Bracket (L H : ℕ → ℝ) (C : ℝ) : Prop where
  pos : ∀ n, 0 < L n
  lower : ∀ m n, L m * L n ≤ L (m+n)
  upper : ∀ m n, H (m+n) ≤ H m * H n
  le : ∀ n, L n ≤ H n
  gap : ∀ n, H n ≤ C * L n

def rate (L : ℕ → ℝ) (n : ℕ) := log (L n) / n

def value (L : ℕ → ℝ) := sSup ((rate L) '' Ici 1)

variable {L H : ℕ → ℝ} {C : ℝ} (h : Bracket L H C)

include h

theorem Bracket.high (n : ℕ) : 0 < H n := (h.pos n).trans_le (h.le n)

theorem Bracket.C_one : 1 ≤ C := by
  have ht := (h.le 0).trans (h.gap 0)
  exact le_of_mul_le_mul_right ((one_mul _).le.trans ht) (h.pos 0)

theorem Bracket.repeat_low (n : ℕ) {m : ℕ} (hm : 0 < m) :
    L n ^ m ≤ L (m*n) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _|m
    · simp
    rw [pow_succ,Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (h.pos _).le).trans (h.lower _ _)

theorem Bracket.repeat_high (n : ℕ) {m : ℕ} (hm : 0 < m) :
    H (m*n) ≤ H n ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _|m
    · simp
    rw [pow_succ,Nat.succ_mul]
    exact (h.upper _ _).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (h.high _).le)

theorem Bracket.cross {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    rate L m ≤ rate H n := by
  have hx := (h.repeat_low m hn).trans ((h.le _).trans
    (by rw [Nat.mul_comm]; exact h.repeat_high n hm : H (n*m) ≤ H n ^ m))
  have hy := Real.log_le_log (pow_pos (h.pos _) _) hx
  rw [Real.log_pow,Real.log_pow] at hy
  unfold rate
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < m) (by positivity : (0:ℝ) < n)]
  rwa [mul_comm _ (n:ℝ),mul_comm _ (m:ℝ)]

end Pressure
end PMix.Fixed
