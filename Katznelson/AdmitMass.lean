module
public import Katznelson.Cells

/-! Allocate a proportion γ of each cell uniformly across the grid
points reserved for that cell. No division by a zero cell mass. -/
@[expose] public section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal
namespace Cells
variable {δ α γ : ℝ} {k m : ℕ} (C : Cells δ k)

def weight (i : Fin k) := (C.partLaw i).real Set.univ

theorem weights : ∑ i, C.weight i = 1 := (C.total Set.univ).trans probReal_univ

structure Slots (γ : ℝ) (f : Fin m → Spin) where
  pos : 0 < m
  kept : 0 < γ
  block : Fin k → Finset (Fin m)
  poss : ∀ i, 0 < (block i).card
  sep : Pairwise (Function.onFun Disjoint block)
  large : ∀ i, (m:ℝ)*γ*C.weight i ≤ (block i).card
  join : ∀ i, ∀ l ∈ block i, f l = C.point i

namespace Slots
variable {C} {f : Fin m → Spin} (S : C.Slots γ f)

def coeff (l : Fin m) (i : Fin k) : ℝ :=
  if l ∈ S.block i then γ / (S.block i).card else 0

theorem coeff_nonneg (l : Fin m) (i : Fin k) : 0 ≤ S.coeff l i := by
  have := S.kept
  unfold coeff
  split <;> positivity

theorem summed (i : Fin k) : ∑ l, S.coeff l i = γ := by
  have := S.poss i
  simp only [coeff,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

theorem capacity (l : Fin m) : ∑ i, S.coeff l i * C.weight i ≤ 1/(m:ℝ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast S.pos
  by_cases h : ∃ i, l ∈ S.block i
  case neg =>
    push Not at h
    simp only [coeff,ite_eq_right (h _),zero_mul,sum_const_zero]
    positivity
  obtain ⟨i,hi⟩ := h
  rw [sum_eq_single i]
  · have hi' := S.poss i
    rw [coeff,ite_eq_left hi,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hm,
      one_mul,mul_comm _ (m:ℝ),← mul_assoc]
    exact S.large i
  · intro j _ hji
    have hn : l ∉ S.block j := fun hj => disjoint_left.mp (S.sep hji) hj hi
    simp [coeff,hn]
  simp

end Slots

end Cells

end Katznelson.Spacer
end
