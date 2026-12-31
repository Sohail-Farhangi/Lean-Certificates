module

public import PCoeff.Gauge

/-! # No-hit probabilities: a quantitative recursion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare


variable {s : ℕ → ℝ} {r e a : ℝ}

theorem stability (h0 : s 0 = 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hd : ∀ n, |s (n+1) - s n * r| ≤ e) (n : ℕ) :
    |s n - r^n| ≤ n * e := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    calc
      _ = |s (n+1) - s n * r + (s n - r^n) * r| := by rw [pow_succ]; ring_nf
      _ ≤ |s (n+1) - s n * r| + |(s n - r^n) * r| := abs_add_le _ _
      _ ≤ e + ↑n * e := by
        rw [abs_mul,abs_of_nonneg hr.1]
        exact add_le_add (hd _) ((mul_le_of_le_one_right (abs_nonneg _) hr.2).trans ih)
      _ = _ := by push_cast; ring

theorem gap (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ s i - s (i+1) ∧ s i - s (i+1) ≤ a)
    (n m : ℕ) : 0 ≤ s (n-m) - s n ∧ s (n-m) - s n ≤ m * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.sub_sub,Nat.cast_succ,add_mul,one_mul]
    by_cases h : n ≤ m
    · rw [Nat.sub_eq_zero_of_le h] at ih ⊢
      exact ⟨ih.1,ih.2.trans (le_add_of_nonneg_right ha)⟩
    · have hi := hs (n-m-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n-m)] at hi
      constructor <;> linarith [hi.1,hi.2,ih.1,ih.2]

/-- Far counts occurrences after only the first n-m positions have been
excluded. The cost of ignoring the final m positions is bounded by pair
probabilities, so no asymptotics of higher joint moments are needed. -/
theorem estimate (h0 : s 0 = 1) (hr : r ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (hs : ∀ i, 0 ≤ s i - s (i+1) ∧ s i - s (i+1) ≤ a)
    (m : ℕ) (d : ℝ) (far : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ far i - (s i - s (i+1)) ∧ far i - (s i - s (i+1)) ≤ m * d)
    (hf : ∀ i, |far i - s (i-m)*(1-r)| ≤ e) (n : ℕ) :
    |s n - r^n| ≤ n * (e + m*d + m*a*(1-r)) := by
  apply stability h0 hr
  intro i
  have h := gap ha hs i m
  have h₁ := mul_nonneg h.1 (sub_nonneg.mpr hr.2)
  have h₂ := mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hr.2)
  have h₃ := abs_le.mp (hf i)
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,(hp i).1,(hp i).2])

end Rare
end PMix.Fixed
