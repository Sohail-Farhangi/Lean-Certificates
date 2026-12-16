module
public import Katznelson.TapeBound

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {M n b N U C J P : ℕ}

theorem radius (hb : 2 ≤ b) (hb' : M < (b+1)^8) {r X : ℝ}
    (hr : r^4 ≤ M) (hx : X ≤ b) :
    2^n*(r+X) ≤ ((2^n * (5*b^2):ℕ):ℝ) := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have he : r^4 < (((b:ℝ)+1)^2)^4 := by
    rw [← pow_mul]
    exact hr.trans_lt (by exact_mod_cast hb')
  have hu : r < ((b:ℝ)+1)^2 := by
    by_contra! hh
    exact he.not_ge (pow_le_pow_left₀ (sq_nonneg _) hh _)
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem small_count (hb : 2 ≤ b) (hb' : b^8 ≤ M) (ht : M ≤ 8*N)
    (hn : 16*(20*2^n+1)^2 ≤ b) :
    (4*(2^n * (5*b^2))+1)^2*b ≤ N/2+1 := by
  have hp : 4*(2^n * (5*b^2))+1 ≤ (20*2^n+1)*b^2 := by
    rw [add_mul,one_mul]
    have hh : 1 ≤ b^2 := by nlinarith
    convert Nat.add_le_add (le_refl (20*2^n*b^2)) hh using 1
    ring
  have he : 16*((4*(2^n * (5*b^2))+1)^2*b) ≤ 8*N := by
    apply le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hp 2)))
    apply le_trans _ (hb'.trans ht)
    rw [show 16 * (((20*2^n+1)*b^2)^2*b) = 16*(20*2^n+1)^2*b^5 by ring]
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem batches (hc : 0 < C) (hm : 8*C ≤ M) :
    let j := M/(4*C)
    0 < j ∧ j ≤ C*j ∧ 4*(C*j) ≤ M ∧ M ≤ 8*(C*j) := by
  let j := M/(4*C)
  have h : 0 < j := Nat.div_pos (by omega) (by omega)
  have ht := Nat.mul_div_le M (4*C)
  have hi := Nat.lt_mul_div_succ M (show 0 < 4*C by omega)
  change M < 4*C*(j+1) at hi
  rw [mul_add,mul_one] at hi
  refine ⟨h,Nat.le_mul_of_pos_left j hc,by rw [← mul_assoc];exact ht,?_⟩
  change M ≤ 8*(C*j)
  nlinarith [Nat.le_mul_of_pos_right C h]

end Katznelson.FiniteRotation.Table
end
