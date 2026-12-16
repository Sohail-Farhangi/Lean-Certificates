module
public import Katznelson.ProbeRoom

/-! One choice works simultaneously for every bounded charge vector and satisfies both uniform rarity estimates; no local lemma is used. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]


variable [DecidableEq Y] [AddCommGroup Y]
theorem choose_array {R : ℕ} (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2) (hp : 0 < k)
    (hr : r = rows d W H) (hh : 0 < H)
    (hn : (4*(R+1)+1)^2 * N ≤ m / 2 + 1) (hl : H*k ≤ N^2)
    (hq : ∀ i, (N^5)^2 < q i) (ht : ∀ i, q i ≤ N^30) (hM : Real.pi ≤ (N^5:ℕ))
    (hy : N^(20*((H+W)*k)) ≤ Fintype.card Y)
    (hy' : Fintype.card Y ≤ N^(60*((H+W)*k)))
    {a : Fin (N^6) → Y} (hf : Free a (2*((H+W)*k)))
    {ν : ℝ} (hν : 0 < ν) (hcost : (2*(W:ℝ)+2) ≤ ν*H) :
    ∃ u : Y → Grid q, Rare (N^(tax W)) (R+1) u ∧ Heights s d (N^5) R W u a ν := by
  have hv : 2*(tax W) ≤ r := by
    rw [hr,rows,tax,price]
    omega
  have hm : 4*m ≤ N^2 := by
    have h : 0 < r := by unfold tax at hv; omega
    have hg : r*(4*m) = k := by simpa only [Axis,Point,Fintype.card_prod,Fintype.card_fin] using hc
    exact (Nat.le_mul_of_pos_left _ h).trans (hg.le.trans hk)
  obtain ⟨u,hu,he⟩ := pick hn hq hM (by omega) hp hv (sample_room hN hk hp hh hy)
    (scenario q s d W k (H*k) a) (room ht hN hc hk hy' hl hp hr)
  have hg : Free a (2*(H*k+W)) := by
    intro v h₁ h₂
    have ht' : W ≤ W*k := Nat.le_mul_of_pos_right _ hp
    apply hf v _ h₂
    rw [add_mul]
    omega
  refine ⟨u,hu,potentials hq hM hg (by positivity) (mesh hN hm hl) hν ?_ he⟩
  rw [Nat.cast_mul,← mul_assoc,mul_comm (ν * _)]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end Katznelson.Probes
end
