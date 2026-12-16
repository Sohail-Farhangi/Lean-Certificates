module
public import Katznelson.TapeBound

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {M m n b N U C J P : ℕ}

theorem choose_base (hm : m^8 ≤ M) :
    ∃ b : ℕ, m ≤ b ∧ b^8 ≤ M ∧ M < (b+1)^8 := by
  have he : ∃ a : ℕ, M < (a+1)^8 :=
    ⟨M,(Nat.lt_succ_self M).trans_le (Nat.le_self_pow (by decide) _)⟩
  let b := Nat.find he
  have hh : M < (b+1)^8 := Nat.find_spec he
  refine ⟨b,?_,?_,hh⟩
  · by_contra! h
    exact hh.not_ge ((Nat.pow_le_pow_left (show b+1 ≤ m from h) _).trans hm)
  by_cases h : b = 0
  · simp [h]
  have ht := Nat.find_min he (show b-1 < Nat.find he from Nat.sub_lt (by omega : 0 < b) one_pos)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ b),not_lt] at ht

theorem counted (hb : 2 ≤ b) (hb' : M < (b+1)^8)
    (hm : 3 ≤ M) (hu : 2*U+1 ≤ M) (hn : n ≤ M)
    (ht : N ≤ M) (hj : J ≤ M) (hj' : 0 < J)
    (hc : M ≤ 8*C*J) (hp : 100000*(n+1)*C < P) :
    Fintype.card (Tape n M N J U) ^ 2 < b^(J*P) := by
  have hw : M ≤ b^16 := hb'.le.trans
    ((Nat.pow_le_pow_left (by nlinarith : b+1 ≤ b^2) _).trans (by rw [← pow_mul]))
  have he := (tape_bound hm hu hn ht hj).trans (Nat.pow_le_pow_left hw _)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left he 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  have hk : 16 * ((10*n+3) * M) * 2 ≤ 16 * ((10*n+3) * (8*C*J)) * 2 := by
    gcongr
  rw [← mul_assoc]
  apply hk.trans_lt
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hp hj')
  ring_nf
  omega

end Katznelson.FiniteRotation.Table
end
