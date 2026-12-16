module
public import Katznelson.ProbeBudget

/-! The same parameter region makes both the ordinary union bound and the accumulated rounding error work. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]


theorem room (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k)))
    (hl : H*k ≤ N^2) (hp : 0 < k) (hr : r = rows d W H) :
    Fintype.card (Log q d W k (H*k) (Fin (N^6)) Y) +
    Fintype.card (Grid q)*Fintype.card Y*(k*N^(tax W))^k < N^(k*(r/2)) := by
  apply lt_of_le_of_lt (Nat.add_le_add (budget hq hN hc hk hy hl)
    (sample_budget (d:=d) hq hN hc hk hy))
  rw [← two_mul,hr,rows,Nat.mul_div_cancel_left _ (by decide),mul_add,mul_one,
    mul_comm k (price d W H),pow_add,mul_comm (N^_)]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega) (base_power hN k hp))
    (by positivity)

theorem sample_room (hN : 6 ≤ N) (hk : k ≤ N^2) (hp : 0 < k) (hh : 0 < H)
    (hy : N^(20*((H+W)*k)) ≤ Fintype.card Y) :
    k*N^(tax W) ≤ Fintype.card Y := by
  apply le_trans _ hy
  apply le_trans (Nat.mul_le_mul_right _ hk)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have ht : H+W ≤ (H+W)*k := Nat.le_mul_of_pos_right _ hp
  unfold tax
  omega

theorem mesh (hN : 6 ≤ N) (hm : 4*m ≤ N^2) (hl : H*k ≤ N^2) :
    (4*m:ℕ)*((H*k:ℕ)*(4/((N^5:ℕ):ℝ))) ≤ 1 := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have hb : 4*m*(H*k*4) ≤ N^5 := by
    apply (Nat.mul_le_mul hm (Nat.mul_le_mul hl (show 4 ≤ N by omega))).trans
    exact le_of_eq (by ring)
  exact_mod_cast hb

end Katznelson.Probes
end
