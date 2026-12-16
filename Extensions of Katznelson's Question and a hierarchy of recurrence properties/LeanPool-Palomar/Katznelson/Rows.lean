module
public import Katznelson.Fresh
public import Katznelson.Pulse

/-! Specifications of a row address. A test at i reads only a prefix
of the X coordinates and exactly the i-th Y multiplier. Row count
and output dimension are independent parameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

structure Rows (n M s : ℕ) where
  D : Fin M → Type
  add : ∀ l, AddCommGroup (D l)
  fd : ∀ l, Fintype (D l)
  cheap : ∀ l, Fintype.card (D l) ≤ M^(12*n)
  push : Fin n → ∀ l, D l
  K : Type
  fk : Fintype K
  key : Fin n → (∀ l, D l) → (Fin n → ℤ) → Fin M → K
  c : Fin n → (∀ l, D l) → Fin M → ℂ
  unit : ∀ i x l, ‖c i x l‖ = 1
  stable : ∀ i x y d l, x l = y l → key i x d l = key i y d l ∧ c i x l = c i y l
  translate : ∀ i j x d d', (∀ a : Fin n, a.val ≤ i.val →
      d' a = d a + lead (some j) a) →
    ∀ l, key i (x+push j) d' l = key i x d l
  phase : ∀ i j x l, ‖c i (x + push j) l -
      ch (later (some j) i.val) (root s) * c i x l‖ ≤ 1/(M:ℝ)
  p : Fin M → Fin n → ℕ
  large : ∀ l i, M^2 < p l i
  addr : ∀ l i, D l →+ ZMod (p l i)
  increment : ∀ l i j, addr l i (push j l) = (lead (some j) i : ℤ)
  read : ∀ k i x y d d' l l', key k x d l = key i y d' l' →
    l = l' ∧ k = i ∧ ∀ j : Fin n, j.val ≤ k.val →
      addr l j (x l) - (d j:ℤ) = addr l j (y l) - (d' j:ℤ)

attribute [instance] Rows.add Rows.fd Rows.fk

namespace Rows
variable {n M s : ℕ} (H : Rows n M s)
abbrev V := ∀ l, H.D l
abbrev Seed (P : ℕ) := Ink (H.K × Fin P)
variable {P : ℕ}

def vec (z : H.Seed P) (i : Fin n) (x : H.V) (d : Fin n → ℤ) (q : Fin P) :=
  probe z (fun l => (H.key i x d l,q)) (H.c i x)

theorem translated (z : H.Seed P) (i j : Fin n) (x : H.V) (d d' : Fin n → ℤ)
    (h : ∀ a : Fin n, a.val ≤ i.val → d' a = d a + lead (some j) a) (q : Fin P) :
    ‖H.vec z i (x+H.push j) d' q -
      ch (later (some j) i.val) (root s) * H.vec z i x d q‖ ≤ 8 := by
  simp only [vec,probe]
  rw [mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hm := (show 0 ≤ (M:ℝ) by positivity)
  apply (sum_le_sum (g := fun _ => 1/(M:ℝ) * 4) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    rcases eq_or_lt_of_le hm with ht | ht
    · rw [← ht]; norm_num
    rw [mul_one_div,div_self ht.ne']
    norm_num
  rw [H.translate i j x d d' h l,← mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul (H.phase i j x l) (entry_bound _ _) (norm_nonneg _) (by positivity)

theorem touched (z : H.Seed P) (i : Fin n) (x y : H.V) (d : Fin n → ℤ)
    (r : Fin M) (h : ∀ l, l ≠ r → x l = y l) (q : Fin P) :
    ‖H.vec z i y d q - H.vec z i x d q‖ ≤ 8 := by
  simp only [vec,probe]
  rw [← sum_sub_distrib,sum_eq_single r]
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,H.unit,H.unit,one_mul,one_mul]
    exact (add_le_add (entry_bound _ _) (entry_bound _ _)).trans (by norm_num)
  · intro l _ hl
    obtain ⟨h₁,h₂⟩ := H.stable i x y d l (h _ hl)
    rw [h₁,h₂,sub_self]
  simp

end Rows
end Katznelson.FiniteRotation
end
