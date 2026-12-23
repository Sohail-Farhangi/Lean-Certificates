module
public import Witness.Dynamics
/-! Countable good sets, and almost sure eventual control. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

structure Budget (δ : ℕ → ℝ) (b : ℝ) : Prop where
  positive : ∀ j, 0 < δ j
  sum : Summable δ
  total : ∑' j, δ j < b

namespace Budget
variable {δ : ℕ → ℝ} {b : ℝ} (h : Budget δ b)
include h
theorem scale {c : ℝ} (hc : 0 < c) : Budget (fun j => c * δ j) (c*b) := by
  refine ⟨fun j => mul_pos hc (h.positive j),h.sum.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_lt_mul_of_pos_left h.total hc

theorem measure {E : ℕ → Set X} (hE : ∀ j, μ.real (E j) ≤ δ j) :
    ∑' j, μ (E j) < ENNReal.ofReal b := by
  have h0 := fun j => (h.positive j).le
  have hs : ENNReal.ofReal (∑' j, δ j) < ENNReal.ofReal b := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ((h0 0).trans (h.sum.le_tsum 0 (fun j _ => h0 j)))]
    exact h.total
  refine lt_of_le_of_lt ?_ hs
  rw [ENNReal.ofReal_tsum_of_nonneg h0 h.sum]
  apply ENNReal.tsum_le_tsum
  intro j
  have hle := ENNReal.ofReal_le_ofReal (hE j)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle

theorem good {E : ℕ → Set X} (hM : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, 1 - δ j ≤ μ.real (E j)) :
    1-b < μ.real (⋂ j, E j) ∧ (∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E j) := by
  have hb := h.measure (μ := μ) (E := fun j => (E j)ᶜ) (fun j => by
    rw [measureReal_compl (hM j),probReal_univ]
    linarith [hE j])
  constructor
  · have hu := lt_of_le_of_lt (measure_iUnion_le (μ := μ) (fun j => (E j)ᶜ)) hb
    rw [← compl_iInter] at hu
    have hp := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu
    rw [← measureReal_def,measureReal_compl (MeasurableSet.iInter hM),probReal_univ] at hp
    linarith
  · filter_upwards [ae_eventually_notMem (μ := μ) (s := fun j => (E j)ᶜ)
      (ne_of_lt (hb.trans_le le_top))] with x hx
    simpa using hx
end Budget

theorem budget_exists {b : ℝ} (hb : 0 < b) : ∃ δ, Budget δ b := by
  refine ⟨fun j : ℕ => b/4*(1/2)^j, fun j => by positivity,
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _,?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith

end Witness
