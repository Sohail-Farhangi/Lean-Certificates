module
public import Covers.ExactLag

/-! Signed words at arbitrary finite cutoffs. The unit shift enters only through the initial carry. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

structure Radices where
  v : ℕ → ℤ
  Q : ℕ → ℤ
  F : ℕ → ℤ
  m : ℕ → ℤ
  ε : ℕ → ℝ
  ramp : ∀ i, Ramp (F i) (ε i)
  hv : ∀ i, 0 < v i
  hQ : ∀ i, 0 < Q i
  hF : ∀ i, 0 < F i
  hm : ∀ i, 0 < m i
  hd : ∀ i, m i ∣ v i
  parity : ∀ i, 2 ∣ Q i

def Radices.place (P : Radices) : ℕ → ℤ
  | 0 => 1
  | i+1 => P.place i * (P.v i * (P.Q i * P.F i))

theorem Radices.pos (P : Radices) (i : ℕ) : 0 < P.place i := by
  induction i with
  | zero => exact Int.one_pos
  | succ i ih =>
    rw [place]
    exact mul_pos ih (mul_pos (P.hv i) (mul_pos (P.hQ i) (P.hF i)))

/-- A word of intended movements. At an unused position set both
coefficients to zero; reversal uses their negatives. Only the inequalities
on the resulting signed coefficients matter. -/
structure Walk (P : Radices) where
  a : ℕ → ℤ
  e : ℕ → ℤ
  δ : ℤ
  start : |δ| ≤ 1
  evenLow : ∀ i, 2 ∣ a i
  evenHigh : ∀ i, 2 ∣ e i
  low : ∀ i, |a i|+1 ≤ P.v i
  high : ∀ i, |e i|+1 ≤ P.Q i
  budget : ∀ i, ((|a i|+1:ℤ):ℝ)/P.v i ≤ P.ε i

namespace Walk
variable {P : Radices} (w : Walk P)

def lower : ℕ → ℤ
  | 0 => w.δ
  | i+1 => lower i + P.place i * (w.a i + P.v i * w.e i)

theorem limited (i : ℕ) : |w.lower i| ≤ P.place i := by
  induction i with
  | zero => exact w.start
  | succ i ih =>
    have hd := P.pos i
    have hv := P.hv i
    have hm : 1 + |w.a i + P.v i * w.e i| ≤ P.v i * (P.Q i * P.F i) := by
      have hu := abs_add_le (w.a i) (P.v i * w.e i)
      rw [abs_mul,abs_of_pos hv] at hu
      have hh := mul_le_mul_of_nonneg_left (w.high i) hv.le
      have hf := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ P.F i from P.hF i) (P.hQ i).le
      rw [mul_one] at hf
      apply le_trans _ (mul_le_mul_of_nonneg_left hf hv.le)
      rw [mul_add,mul_one] at hh
      have ha := w.low i
      omega
    rw [lower,Radices.place]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_left hm hd.le
    rw [mul_add,mul_one] at h
    exact (add_le_add_left ih _).trans h

end Walk

end Katznelson.FourCopies
end
