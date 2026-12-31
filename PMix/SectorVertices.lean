module

public import PMix.SectorWidth

/-! # Reconstructing the vertex heights from an even reversal roof -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

variable {k : ℕ}

structure Vertices (r : Fin k → ℝ) (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  roof : ∀ i : Fin k, r i = a i.val + a (i.val+1) - a k

namespace Vertices

def alt (r : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => if h : m < k then r ⟨m,h⟩ - alt r m else 0

def zipper (r : Fin k → ℝ) (m : ℕ) :=
  alt r m + if Even m then 0 else alt r k

theorem valid (hk : Even k) (r : Fin k → ℝ) : Vertices r (zipper r) := by
  refine ⟨by simp [zipper,alt],?_⟩
  intro i
  simp only [zipper,alt,dite_eq_left i.isLt,ite_eq_left hk,Nat.even_add_one]
  by_cases h : Even i.val <;> simp [h] <;> ring

theorem alt_bound {r : Fin k → ℝ} {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i, |r i| ≤ C) (m : ℕ) :
    |alt r m| ≤ m * C := by
  induction m with
  | zero => simp [alt]
  | succ m ih =>
    rw [alt,Nat.cast_succ,add_mul,one_mul,add_comm]
    split
    · exact (abs_sub _ _).trans (add_le_add (hr _) ih)
    · rw [abs_zero]
      exact add_nonneg hc (mul_nonneg (by positivity) hc)

theorem bound {r : Fin k → ℝ} {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i, |r i| ≤ C)
    {m : ℕ} (hm : m ≤ k) : |zipper r m| ≤ 2 * k * C := by
  have h := (alt_bound hc hr m).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hc)
  unfold zipper
  apply le_trans (abs_add_le _ _)
  rw [mul_assoc,two_mul]
  refine add_le_add h ?_
  split
  · rw [abs_zero]
    exact mul_nonneg (by positivity) hc
  exact alt_bound hc hr k

end Vertices
end PMix.Reversal
