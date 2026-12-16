module
public import Katznelson.ProbeSize

/-! Counting the two types of trials with one and the same exponent. Its value does not depend on the final accuracy of the high map. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]

def price (d W H : ℕ) := 30 + 60*(H+W) + (33*d+8)*H + 2 + (7*W+1)
def rows (d W H : ℕ) := 2*(price d W H + 1)
def tax (W : ℕ) := 7*W+1

theorem budget (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k)))
    (hl : H*k ≤ N^2) :
    Fintype.card (Log q d W k (H*k) (Fin (N^6)) Y) ≤ N^(price d W H*k) := by
  have ht := tape_size (d:=d) hq (hc.le.trans hk) hN (H*k)
  have he : Fintype.card (Fin k → Fin (H*k)) ≤ (N^2)^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_left hl _
  have hs : Fintype.card (Fin k → Fin W → Symbol (Fin (N^6))) ≤ ((N^7)^W)^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (sign_size (Fintype.card_fin _).le hN) W) k
  unfold Log
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  apply (Nat.mul_le_mul (grid_size hq hc) (Nat.mul_le_mul hy
    (Nat.mul_le_mul ht (Nat.mul_le_mul he hs)))).trans
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  unfold price
  exact le_of_le_of_eq (Nat.le_add_right _ k) (by ring)

theorem sample_budget (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k))) :
    Fintype.card (Grid q)*Fintype.card Y*(k*N^(tax W))^k ≤ N^(price d W H*k) := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul (grid_size hq hc) hy)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) k)).trans
  simp only [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  unfold tax price
  exact le_of_le_of_eq (Nat.le_add_right _ ((33*d+8)*H*k)) (by ring)

end Katznelson.Probes
end
