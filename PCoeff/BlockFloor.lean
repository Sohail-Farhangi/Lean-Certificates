module

public import PCoeff.Growth

/-! # An exponential floor from finitely many safe block sums -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

open Real
variable {B : ℕ → ℝ} {c r : ℝ} {N : ℕ}


theorem block_floor (hs : ∀ m n, B m * B n ≤ B (m+n))
    (hc : 0 < c) (hr : 0 < r) (hr' : r < 1)
    (hn : 0 < N) (ht : r^N ≤ c) (hb : ∀ n ≤ N, c ≤ B n) :
    ∀ n, c*r^n ≤ B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n ≤ N
    · exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hr.le hr'.le)).trans (hb _ he)
    have hi := ih (n-N) (by omega)
    have hn' : n-N+N = n := Nat.sub_add_cancel (by omega)
    have hp := hs (n-N) N
    rw [hn'] at hp
    apply le_trans _ hp
    have h0 := mul_nonneg hc.le (pow_nonneg hr.le (n-N))
    calc
      c * r^n = c * r^(n-N) * r^N := by rw [mul_assoc,← pow_add,hn']
      _ ≤ _ := mul_le_mul hi (ht.trans (hb N le_rfl)) (pow_nonneg hr.le N) (h0.trans hi)

end Pressure
end PMix.Fixed
