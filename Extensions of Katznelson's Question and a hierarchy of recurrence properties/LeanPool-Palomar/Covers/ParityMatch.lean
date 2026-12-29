module
public import Katznelson.Defs

/-! The boundary matching in §25: phase weights are indexed by parity before reduction. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

def Corner (i : ℤ) : Prop := i = 0 ∨ i = 1

def mass (x : ℝ) (i : ℤ) := if i = 0 then 1 - x else x

structure Bridge (ε x y : ℝ) (k : ℤ) : Prop where
  old : 0 ≤ x ∧ x ≤ 1
  new : 0 ≤ y ∧ y ≤ 1
  step : -1 ≤ k ∧ k ≤ 1
  same : k = 0 → |x - y| ≤ ε
  up : k = 1 → 1 - x ≤ ε ∧ y ≤ ε
  down : k = -1 → x ≤ ε ∧ 1 - y ≤ ε

theorem mass_bounds {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (i : ℤ) :
    0 ≤ mass x i ∧ mass x i ≤ 1 := by
  unfold mass
  split <;> constructor <;> linarith [h.1,h.2]

theorem Bridge.corners {ε x y : ℝ} {k i j : ℤ} (h : Bridge ε x y k)
    (hi : Corner i) (hj : Corner j) (hp : (i - (k+j)) % 2 = 0) :
    |mass x i - mass y j| ≤ ε ∧
      (i = k + j ∨ mass x i ≤ ε ∧ mass y j ≤ ε) := by
  have hh := h.step
  have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have ⟨ha,hb⟩ := h.old
  have ⟨hc,hd⟩ := h.new
  rcases hk with rfl|rfl|rfl
  · have ⟨hx,hy⟩ := h.down rfl
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> (try omega) <;> norm_num [mass] <;>
      simp only [abs_le] <;> (repeat' constructor) <;> linarith
  · have e : i = j := by unfold Corner at hi hj; omega
    subst j
    refine ⟨?_,Or.inl (zero_add _).symm⟩
    unfold mass
    split
    · rw [show 1 - x - (1 - y) = -(x-y) by ring,abs_neg]
      exact h.same rfl
    exact h.same rfl
  have ⟨hx,hy⟩ := h.up rfl
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> (try omega) <;> norm_num [mass] <;>
    simp only [abs_le] <;> (repeat' constructor) <;> linarith

end Katznelson.FourCopies
end
