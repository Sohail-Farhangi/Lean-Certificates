module

public import PCoeff.ClockDirection

/-! # Ratio comparison for source fractions on tower bases -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


theorem area (h : Walk p l r) (hx : Widths l y x) (hy : Normalized y) :
    tick l ⬝ᵥ x = 1 := by
  rw [tick,← dotProduct_mulVec,← (h.width_iff.mp hx).2]
  simpa [dotProduct] using hy.2

theorem width_bound (h : Walk p l r) (hx : Widths l y x) (hy : Normalized y) (i : Fin k)
    (hm : a⁻¹ ≤ tick l i) (ha : 0 < a) : x i ≤ a := by
  have h₁ : tick l i * x i ≤ 1 := by
    rw [← area h hx hy,dotProduct]
    exact single_le_sum (fun j _ ↦ mul_nonneg
      (by rw [tick_eq]; positivity) ((h.width_iff.mp hx).1 j).le) (mem_univ i)
  have h₂ := (mul_le_mul_of_nonneg_right hm ((h.width_iff.mp hx).1 i).le).trans h₁
  simpa only [mul_one] using (inv_mul_le_iff₀ ha).mp h₂

theorem close_dot {w' : Fin k → ℝ} (h : Close z y d) (hx : 0 ≤ x) (hu : 0 ≤ a)
    (hw : 0 ≤ w') (he : a * (z ⬝ᵥ x) ≤ z ⬝ᵥ w') :
    a * (y ⬝ᵥ x) ≤ (1+d) * (y ⬝ᵥ w') := by
  obtain ⟨m,hm,h₁,h₂⟩ := h
  have hlo : m * (y ⬝ᵥ x) ≤ z ⬝ᵥ x := by
    simp only [dotProduct,mul_sum,← mul_assoc]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h₁ i) (hx i)
  have hhi : z ⬝ᵥ w' ≤ ((1+d)*m) * (y ⬝ᵥ w') := by
    simp only [dotProduct,mul_sum,← mul_assoc]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h₂ i) (hw i)
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_left hlo hu,he,hhi]

end Clock

end PMix.Fixed
