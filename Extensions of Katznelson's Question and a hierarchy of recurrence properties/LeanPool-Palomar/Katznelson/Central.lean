module
public import Katznelson.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Combinatorics.SetFamily.LYM

/-! A polynomial saving in the middle layer of the cube. -/
@[expose] public section
namespace Katznelson.FiniteRotation
open Finset

theorem middle_even (n : ℕ) : (n+1) * n.centralBinom ^ 2 ≤ (4^n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < n+1 by omega) 2)
    calc
      _ = (n+2) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = ((n+2) * (2 * (2*n+1))^2) * n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n+1)^2 * 16 * (n+1)) * n.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n+1)^2 * 16 * ((n+1) * n.centralBinom^2) := by ring
      _ ≤ (n+1)^2 * 16 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (4:ℕ)]; ring

theorem middle_odd (n : ℕ) : (2*n+1).choose n ≤ 2 * n.centralBinom := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.choose_succ_succ]
    exact (add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)).trans
      (two_mul _).symm.le

theorem middle (k : ℕ) :
    (k/2 + 1) * k.choose (k/2) ^ 2 ≤ (2^k)^2 := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  · rw [show 2*n/2=n by omega,← Nat.centralBinom_eq_two_mul_choose,
      pow_mul (2:ℕ)]
    exact middle_even n
  rw [show (2*n+1)/2=n by omega,pow_succ (2:ℕ),pow_mul (2:ℕ)]
  calc
    _ ≤ (n+1) * (2 * n.centralBinom)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (middle_odd n) _)
    _ = ((n+1)*n.centralBinom^2)*4 := by ring
    _ ≤ (4^n)^2*4 := Nat.mul_le_mul_right _ (middle_even n)
    _ = _ := by rw [mul_pow]; rfl

end Katznelson.FiniteRotation
end
