module
public import Revision.XKSynchronize

/-! Leading digits of sums of distinct powers permit replication of independent linear targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

theorem first_digit (B : ℤ) {a : Stream' ℤ} {n : ℤ} (h : Hindman.FS a n) :
    ∀ d : ℕ, (∀ i, a.get i = B^(d+i)) →
      ∃ k : ℕ, d ≤ k ∧ ∃ z : ℤ, n = B^k*(1+B*z) := by
  induction h with
  | head a =>
    intro d hd
    exact ⟨d,le_rfl,0,by simpa using hd 0⟩
  | of_tail a n _ ih =>
    intro d hd
    obtain ⟨k,hk,h⟩ := ih (d+1) fun i => by rw [Stream'.get_tail,hd]; ring_nf
    exact ⟨k,by omega,h⟩
  | cons a n _ ih =>
    intro d hd
    obtain ⟨k,hk,z,rfl⟩ := ih (d+1) fun i => by rw [Stream'.get_tail,hd]; ring_nf
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨d,le_rfl,B^s*(1+B*z),?_⟩
    rw [show a.head = B^d from hd 0,pow_add,pow_succ]
    ring


end Katznelson.Progression
end
