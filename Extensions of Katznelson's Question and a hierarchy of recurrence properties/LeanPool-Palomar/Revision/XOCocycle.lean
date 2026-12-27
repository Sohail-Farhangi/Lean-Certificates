module
public import Revision.YQShear

/-! §1.5. Iterating a generator in a possibly noncommutative compact structure group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Reduction
variable {Z : Process} {K : Type} [Group K] (a : Z.Y → K)

def forward : ℕ → Z.Y → K
  | 0 => fun _ => 1
  | n+1 => fun z => a (Z.R (n : ℤ) z) * forward n z

def backward : ℕ → Z.Y → K
  | 0 => fun _ => 1
  | n+1 => fun z => (a (Z.R (-(n : ℤ)-1) z))⁻¹ * backward n z

def iterate : ℤ → Z.Y → K
  | .ofNat n => forward (Z := Z) a n
  | .negSucc n => backward (Z := Z) a (n+1)

theorem iter_nat (n : ℕ) : iterate (Z:=Z) a (n:ℤ) = forward (Z:=Z) a n := rfl

theorem iter_neg (n : ℕ) : iterate (Z:=Z) a (-(n:ℤ)) = backward (Z:=Z) a n := by
  cases n <;> rfl

theorem iter_zero (z : Z.Y) : iterate (Z:=Z) a 0 z = 1 := rfl

theorem iter_next (k : ℤ) (z : Z.Y) :
    iterate (Z:=Z) a (k+1) z = a (Z.R k z) * iterate (Z:=Z) a k z := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    rw [show (Int.negSucc n + 1) = -(n:ℤ) by omega, iter_neg]
    change _ = a (Z.R (Int.negSucc n) z) * backward (Z:=Z) a (n+1) z
    rw [backward, show Int.negSucc n = -(n:ℤ)-1 by omega, mul_inv_cancel_left]

theorem iter_prev (k : ℤ) (z : Z.Y) :
    iterate (Z:=Z) a (k-1) z = (a (Z.R (k-1) z))⁻¹ * iterate (Z:=Z) a k z := by
  have hi := iter_next (Z:=Z) a (k-1) z
  rw [sub_add_cancel] at hi
  exact (inv_mul_eq_iff_eq_mul.mpr hi).symm

end Katznelson.Lifting.One
end
