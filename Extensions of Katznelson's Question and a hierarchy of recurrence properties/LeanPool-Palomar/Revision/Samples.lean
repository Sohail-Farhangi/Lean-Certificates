module
public import Revision.Window

/-! At most one pulse is active: exact sample values and a supremum bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


variable {L : ℕ} {α : Torus} {ε : ℝ≥0∞} (w : Window L α ε)

theorem Window.evaluate {n : ℕ} (hn : n < L) (c : ℕ → ℝ) :
    pulse L α w.ψ c (n • α) = c n := by
  have hh : w.ψ (n • α - n • α) ≠ 0 := by rw [sub_self,w.center]; norm_num
  unfold pulse
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [sub_self,w.center,mul_one]
  intro j hj h
  have he : w.ψ (n • α - j • α) = 0 :=
    of_not_not fun hn' => h (w.one _ _ _ (Finset.mem_range.mp hj).le hn.le hn' hh)
  rw [he,mul_zero]

theorem Window.small_value (c : ℕ → ℝ) (x : Torus) (hx : x ∉ w.U) :
    pulse L α w.ψ c x = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  exact mul_eq_zero_of_right _ (of_not_not fun hh => hx
    (w.inside _ _ (Finset.mem_range.mp hi).le hh))

theorem Window.value_le {c : ℕ → ℝ} (x : Torus) {r : ℝ} (hc : ∀ i, |c i| ≤ r) :
    |pulse L α w.ψ c x| ≤ r := by
  by_cases h : ∃ i ∈ Finset.range L, w.ψ (x-i • α) ≠ 0
  · obtain ⟨i,hi,hh⟩ := h
    unfold pulse
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (w.bound _)).trans (hc _)
    intro j hj hn
    exact mul_eq_zero_of_right _ (of_not_not fun h' => hn
      (w.one _ _ _ (Finset.mem_range.mp hj).le (Finset.mem_range.mp hi).le h' hh))
  push Not at h
  have hz : pulse L α w.ψ c x = 0 :=
    Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ (h i hi)
  rw [hz,abs_zero]
  exact (abs_nonneg _).trans (hc 0)

end Katznelson.Square
end
