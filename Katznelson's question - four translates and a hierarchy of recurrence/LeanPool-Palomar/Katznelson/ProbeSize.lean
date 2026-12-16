module
public import Katznelson.ProbeHeights

/-! Explicit price of the grid, sparse tickets and charged tapes, measured as powers of the main parameter. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k : ℕ}
theorem grid_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) = k) :
    Fintype.card (Grid q) ≤ N^(30*k) := by
  unfold Grid
  rw [Fintype.card_pi,pow_mul]
  simpa only [ZMod.card,prod_const,card_univ,hk] using
    prod_le_prod (s:=univ) (fun i _ => h i)

theorem ticket_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) ≤ N^2)
    (hn : 6 ≤ N) :
    Fintype.card (Ticket q d) ≤ N^(33*d) := by
  unfold Ticket
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_sigma,pow_mul]
  apply Nat.pow_le_pow_left
  have hb : (∑ i, q i) ≤ N^32 := by
    have he := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum_const,card_univ,smul_eq_mul] at he
    exact he.trans ((Nat.mul_le_mul_right _ hk).trans (le_of_eq (pow_add N 2 30).symm))
  simp only [ZMod.card]
  have hp := base_power hn 32 (by decide)
  rw [show (33:ℕ)=32+1 by decide,pow_succ]
  nlinarith

theorem sign_size {I : Type} [Fintype I] {a : ℕ} (h : Fintype.card I ≤ N^a)
    (hn : 6 ≤ N) : Fintype.card (Symbol I) ≤ N^(a+1) := by
  unfold Symbol
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,pow_succ]
  have hp : 0 < N^a := by positivity
  nlinarith

theorem tape_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) ≤ N^2)
    (hn : 6 ≤ N) (L : ℕ) :
    Fintype.card (Tape q d L (Fin (N^6))) ≤ N^((33*d+8)*L) := by
  unfold Tape
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  unfold Letter
  rw [Fintype.card_prod,show 33*d+8=33*d+1+(6+1) by omega,pow_add]
  exact Nat.mul_le_mul (sign_size (ticket_size h hk hn) hn)
    (sign_size (Fintype.card_fin _).le hn)

end Katznelson.Probes
end
