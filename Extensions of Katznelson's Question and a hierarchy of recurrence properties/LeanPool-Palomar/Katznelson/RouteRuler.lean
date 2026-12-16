module
public import Katznelson.RouteBlock

/-! The printed question sequence, including a closed formula for infinitely many occurrences of each coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

/-- The question at rank i, with both ranks and profile coordinates
numbered from zero: this is v₂(i+1). -/
def ruler (i : ℕ) := (i+1).factorization 2

theorem ruler_le (i : ℕ) : ruler i ≤ i := by
  have hd : 2^ruler i ∣ i+1 := Nat.ordProj_dvd (i+1) 2
  have hm := Nat.le_of_dvd (Nat.succ_pos _) hd
  exact Nat.le_of_lt_succ (Nat.lt_two_pow_self.trans_le hm)

theorem odd_multiple (k n : ℕ) : ruler (2^k*(2*n+1)-1) = k := by
  have hp : 0 < 2^k*(2*n+1) := by positivity
  rw [ruler,Nat.sub_add_cancel hp,Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1),add_zero]

theorem repeated_question (k n : ℕ) : ∃ i ≥ n, ruler i = k := by
  refine ⟨_,?_,odd_multiple k n⟩
  have := Nat.le_mul_of_pos_left (2*n+1) (Nat.two_pow_pos k)
  omega

end Katznelson.Routing
end
