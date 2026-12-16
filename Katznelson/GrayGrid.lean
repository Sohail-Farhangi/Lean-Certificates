module
public import Katznelson.CarryCuts
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite rectangular enumeration. At a rollover the lower digit returns from its last occurrence to its first. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

variable {m n : ℕ}

def pair (a : Fin (m*n)) : Fin m × Fin n := finProdFinEquiv.symm a

theorem value (a : Fin (m*n)) : a.val = (pair a).2.val+n*(pair a).1.val := by
  have h := finProdFinEquiv_apply_val (pair a)
  rw [pair,Equiv.apply_symm_apply] at h
  exact h

theorem corners {a b : Fin (m*n)} (ha : a.val+1 = m*n) (hb : b.val = 0) :
    (pair a).1.val+1 = m ∧ (pair a).2.val+1 = n ∧
    (pair b).1.val = 0 ∧ (pair b).2.val = 0 := by
  have h := (pair a).1.isLt
  have h' := (pair a).2.isLt
  have h₁ := Nat.mul_le_mul_left n (show (pair a).1.val+1 ≤ m from h)
  have h₂ := value a
  have h₃ := value b
  have h₄ : (pair b).1.val ≤ n*(pair b).1.val := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add,mul_one,mul_comm n m] at h₁
  have h₅ : (pair a).1.val+1 = m := by
    by_contra hn
    have h₆ := Nat.mul_le_mul_left n (show (pair a).1.val+2 ≤ m by omega)
    rw [Nat.mul_add,mul_comm n m] at h₆
    omega
  omega

theorem next {a b : Fin (m*n)} (h : a.val+1 = b.val) :
    ((pair a).1 = (pair b).1 ∧ (pair a).2.val+1 = (pair b).2.val) ∨
    ((pair a).1.val+1 = (pair b).1.val ∧ (pair a).2.val+1 = n ∧ (pair b).2.val = 0) := by
  have h₁ := value a
  have h₂ := value b
  have h₃ := (pair a).2.isLt
  have h₄ := (pair b).2.isLt
  rcases lt_trichotomy (pair a).1.val (pair b).1.val with h₅|h₅|h₅
  · right
    have h₆ := Nat.mul_le_mul_left n (show (pair a).1.val+1 ≤ (pair b).1.val from h₅)
    rw [Nat.mul_add,mul_one] at h₆
    by_cases he : (pair a).1.val+1 = (pair b).1.val
    · omega
    have h₇ := Nat.mul_le_mul_left n (show (pair a).1.val+2 ≤ (pair b).1.val by omega)
    rw [Nat.mul_add] at h₇
    omega
  · exact Or.inl ⟨Fin.ext h₅,by rw [h₅] at h₁; omega⟩
  have h₆ := Nat.mul_le_mul_left n (show (pair b).1.val+1 ≤ (pair a).1.val from h₅)
  rw [Nat.mul_add,mul_one] at h₆
  omega

end Katznelson.Gray
end
