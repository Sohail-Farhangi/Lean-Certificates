module

public import PCoeff.EdgeFinite

/-! # Pigeonhole approximation by a bounded denominator -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Torus

theorem bin {N : ℕ} (hn : 0 < N) (t : ℝ) :
    ∃ j : Fin N, (j.val:ℝ) ≤ N * Int.fract t ∧ N * Int.fract t < j.val + 1 := by
  have hf := Int.fract_nonneg t
  have h : (N:ℝ)* Int.fract t < N := mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one t)
  exact ⟨⟨_,(Nat.floor_lt (by positivity)).mpr h⟩,Nat.floor_le (by positivity),
    Nat.lt_floor_add_one _⟩

theorem close_mod {N : ℕ} (hn : 0 < N) (x : ℝ) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ N ∧ |↑k * x - j| < 1 / N := by
  choose f hf using fun i : Fin (N+1) ↦ bin hn (i.val*x)
  obtain ⟨i,l,hil,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,l,hil,he⟩ : ∃ i l, i < l ∧ f i = f l := by
    rcases lt_or_gt_of_ne hil with h|h
    · exact ⟨i,l,h,he⟩
    exact ⟨l,i,h,he.symm⟩
  refine ⟨⌊l.val*x⌋-⌊i.val*x⌋,(l.val:ℤ) - i.val,by omega,by omega,?_⟩
  have ha := hf i
  have hb := hf l
  rw [he] at ha
  have h₁ : ((↑((l.val:ℤ) - i.val):ℝ) * x - ↑(⌊l.val*x⌋-⌊i.val*x⌋ : ℤ)) =
      Int.fract (l.val*x) - Int.fract (i.val*x) := by
    simp only [Int.cast_sub,Int.cast_natCast,Int.fract]
    ring
  rw [h₁,abs_lt]
  rw [← neg_div,div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> linarith

end Torus

end PMix.Fixed
