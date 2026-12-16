module
public import Katznelson.Descent

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

abbrev Space (r : ℕ) := Fin (r+1) → ℝ

variable {r k : ℕ} {ε : ℝ}

def Wall (k : ℕ) (x : Space r) :=
  (∀ j, |x j| ≤ 1) ∧ (∃ j, |x j| = 1) ∧ ∀ j, k < j.val → x j = 0

def Cell (r : ℕ) (ε : ℝ) (k : ℕ) (l : List (Space r)) :=
  k ≤ r → (∀ x ∈ l, Wall k x) ∧
    ∀ x ∈ l, ∀ y ∈ l, ∀ j, |x j - y j| ≤ k * ε

def axis (r : ℕ) : Cyclic (Space r) 2 where
  S t x := if t = 0 then x else -x
  zeroS := by simp
  addS := by
    intro a b x
    have h (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
    rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
      simp [show (1:ZMod 2)+1 = 0 by decide]

def cone (k : ℕ) (t : ℝ) (x : Space r) (j : Fin (r+1)) :=
  if j.val = k+1 then min t 1 else min 1 (2-t) * x j

theorem next_wall {x : Space r} (h : Wall k x) (hk : k < r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 2) : Wall (k+1) (cone k t x) := by
  have h₀ := ht.1
  have h₁ := ht.2
  have ha : 0 ≤ min 1 (2-t) := by simp; linarith
  have hb : 0 ≤ min t 1 := by simp [h₀]
  refine ⟨fun j => ?_,?_,fun j hj => ?_⟩
  · unfold cone
    split
    · rw [abs_of_nonneg hb]; exact min_le_right ..
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans (h.1 _)
  · rcases le_total t 1 with h'|h'
    · obtain ⟨j,hj⟩ := h.2.1
      have he : j.val ≠ k+1 := by
        intro he
        rw [h.2.2 j (by omega),abs_zero] at hj
        norm_num at hj
      exact ⟨j,by simp [cone,he,min_eq_left (show 1 ≤ 2-t by linarith),hj]⟩
    exact ⟨⟨k+1,by omega⟩,by simp [cone,min_eq_right h']⟩
  simp [cone,ne_of_gt hj,h.2.2 j (by omega)]

end Katznelson.Cubical
end
