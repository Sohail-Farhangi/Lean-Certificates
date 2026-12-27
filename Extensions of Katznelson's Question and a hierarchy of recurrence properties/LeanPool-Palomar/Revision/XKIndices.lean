module
public import Revision.XKMask
public import Revision.XKPeel

/-! Filtered cubes: allow rank r at the first level, and double the support bound at each higher layer. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

def indices (F : Finset I) : Finset (Label I) :=
  (((Finset.range S.d) ×ˢ (Finset.univ : Finset (Finset I)))).filter fun a =>
    F ⊆ a.2 ∧ a.2.card ≤ 2^a.1 * r

theorem index_mem (F : Finset I) (a : Label I) :
    a ∈ indices S r F ↔ a.1 < S.d ∧ F ⊆ a.2 ∧ a.2.card ≤ 2^a.1 * r := by simp [indices]

def cube (F : Finset I) := deck (cubePiece S) (indices S r F)

omit [Fintype I] in
theorem weight {i j : ℕ} {A B : Finset I} (ha : A.card ≤ 2^i*r) (hb : B.card ≤ 2^j*r) :
    (A ∪ B).card ≤ 2^(max i j + 1)*r := by
  have he : 2^(max i j + 1)*r = 2^(max i j)*r + 2^(max i j)*r := by ring
  rw [he]
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide) (le_max_left i j)))) (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide) (le_max_right i j))))

theorem weight_bracket {a b : G} {i j : ℕ} (ha : a ∈ S.N i) (hb : b ∈ S.N j) :
    bracket a b ∈ S.N (max i j + 1) := by
  rcases le_total j i with h|h
  · rw [max_eq_left h]
    exact S.descend i _ ha b
  rw [max_eq_right h]
  simpa [bracket,mul_assoc] using (S.N _).inv_mem (S.descend j _ hb a)


end Katznelson.RightGroup
end
