module
public import Revision.XKZGuard
public import Katznelson.Fibre

/-! Averaging over phases and over bit masks. The choice may depend on the
finite window, not on the forbidden translation to be tested. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {I J : Type} [Fintype J] [Nonempty J]

theorem small_filter (s : Finset I) (f : I → J → Prop) [∀ i, DecidablePred (f i)]
    {L : ℕ} (h : ∀ i ∈ s, #{j | f i j} * L ≤ Fintype.card J) :
    ∃ j, #{i ∈ s | f i j} * L ≤ s.card := by
  by_contra! he
  have hu := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α:=J)) (fun j _ => he j)
  simp only [sum_const,card_univ,smul_eq_mul,← sum_mul,card_filter] at hu
  rw [sum_comm,sum_mul] at hu
  have hb := sum_le_sum h
  simp only [card_filter,sum_const,smul_eq_mul] at hb
  rw [mul_comm (Fintype.card J)] at hu
  exact (not_lt_of_ge hb) hu

theorem choose_offset (s : Finset ℤ) (w : ℤ) {L : ℕ} (h : 0 < L) :
    ∃ j : Fin L, #{x ∈ s | unsafeAt (2*L) (x/w) j} * L ≤ s.card := by
  have : NeZero L := ⟨h.ne'⟩
  apply small_filter s (fun x j => unsafeAt (2*L) (x/w) j)
  intro x hx
  have ht : #{j : Fin L | unsafeAt (2*L) (x/w) j} ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => unique_bad _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
  simpa using Nat.mul_le_mul_right L ht

end Katznelson.Correspondence.Kriz
end
