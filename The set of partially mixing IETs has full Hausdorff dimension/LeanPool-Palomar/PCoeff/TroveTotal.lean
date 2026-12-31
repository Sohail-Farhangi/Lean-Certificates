module

public import PCoeff.TroveDraw

/-! # A single decrement of the total reserve -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem nonneg (hF : ∀ m, 0 ≤ F₀ m) (w : Fin k) (b : ℝ) :
    ∀ m, 0 ≤ draw F₀ w b m := by
  intro m
  by_cases hm : m = w
  · rw [hm,draw,Function.update_self]; exact le_max_left _ _
  rw [draw,Function.update_of_ne hm]
  exact hF _

theorem total (F₀ : Fin k → ℝ) (w : Fin k) (b : ℝ) :
    ∑ m, draw F₀ w b m = (∑ m, F₀ m) - F₀ w + max 0 (F₀ w-b) := by
  have hh : ∑ m ∈ Finset.univ.erase w, draw F₀ w b m =
      ∑ m ∈ Finset.univ.erase w, F₀ m := by
    exact Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.mem_erase.mp hm).1 _ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w),hh,
    ← Finset.sum_erase_add Finset.univ F₀ (Finset.mem_univ w),draw,Function.update_self]
  ring

end Trove
end Bank
end Traverse
end PMix.Fixed
