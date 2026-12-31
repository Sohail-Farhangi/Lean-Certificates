module

public import PMix.SectorRaised

/-! # One uniform choice of the number of tours -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Roof
variable {n : ℕ} (r : Fin (n+1) → ℝ)



theorem space (a : ℕ → ℝ) (m : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, i ≤ n+1 → |a i| ≤ C)
    (hr : 0 < r (Fin.last n)) (hm : 40 * C < m * r 0) :
    Room (n+1) (raised r m a) (m * r 0 / 2) := by
  refine ⟨by linarith,?_,?_,?_⟩
  · intro i hi hi'
    rw [raised_inner r hi hi']
    linarith [(abs_le.mp (h i hi'.le)).1]
  · intro i hi hi'
    rw [raised_inner r hi hi']
    have ht : raised r m a (n+1) = a (n+1) - r (Fin.last n) := by simp [raised]
    rw [ht]
    linarith [(abs_le.mp (h i hi'.le)).1,(abs_le.mp (h _ le_rfl)).2]
  · intro i j hi hi' hj hj'
    rw [raised_inner r hi hi',raised_inner r hj hj',add_sub_add_right_eq_sub]
    linarith [abs_sub (a i) (a j),h i hi'.le,h j hj'.le]

theorem room (hn : 0 < n) (he : Even (n+1)) {K : ℝ} (hK : 0 < K)
    (m : ℕ) (hm : 80 * (n+1 : ℝ) * K < m) (hr : ∀ i, 0 < r i)
    (hb : ∀ i, r i ≤ K * r 0) :
    ∃ a D, Vertices (r ᵥ* product ℝ (tours n m)) a ∧ Room (n+1) a D := by
  have h := Vertices.valid he r
  have hc := (mul_pos hK (hr 0)).le
  have ht (i : Fin (n+1)) : |r i| ≤ K * r 0 := by rw [abs_of_pos (hr _)]; exact hb i
  refine ⟨_,_,raised_valid r h hn m,space r _ m (C := 2 * ((n+1:ℕ):ℝ) * (K * r 0))
    (by have := hr 0; positivity) (fun _ hi ↦ Vertices.bound hc ht hi) (hr _) ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [mul_lt_mul_of_pos_right hm (hr 0)]

end Roof
end PMix.Reversal
