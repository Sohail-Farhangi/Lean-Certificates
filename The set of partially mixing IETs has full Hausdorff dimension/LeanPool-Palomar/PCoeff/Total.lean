module

public import PCoeff.Fiber

/-! # Total mass of an almost diagonal relation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace PairEstimate
variable {F : Space d → ℝ} {g : Space d → Space d → ℝ} {R V : ℝ}
variable (H : PairEstimate g F R V)
include H


theorem total (hV : 0 ≤ V) :
    (∫ x, ∫ y, g x y) ≤ 2 * V * ∫ x, cone R x*(F x)^2 := by
  have hi := H.trunc_prod.integral_prod_left
  have hj := H.trunc_prod.integral_prod_right
  have h₁ : Integrable (Function.uncurry g) (volume.prod volume) :=
    compact_Fubini H.gc R R (fun x y h ↦
      ⟨le_of_not_gt fun h' ↦ h (H.vanish (.inl h')),le_of_not_gt fun h' ↦ h (H.vanish (.inr h'))⟩)
  have hx (x : Space d) : Integrable (g x) volume :=
    loc_int (H.gc.comp (show Continuous (fun y : Space d ↦ (x,y)) by fun_prop)) R
      (fun _ hy ↦ H.vanish (.inr hy))
  have h₂ : ∀ x, (∫ y, g x y) ≤ (∫ y, trunc g F x y)+(∫ y, trunc g F y x) := by
    intro x
    rw [← integral_add (H.slice x) (H.swapped x)]
    exact integral_mono (hx x) ((H.slice x).add (H.swapped x)) (trunc_le H.gn H.symm H.le x)
  have h := integral_mono h₁.integral_prod_left (hi.add hj) h₂
  erw [integral_add hi hj] at h
  change (∫ x, ∫ y, g x y) ≤ (∫ x, ∫ y, trunc g F x y) + (∫ y, ∫ x, trunc g F x y) at h
  rw [← integral_integral_swap H.trunc_prod] at h
  linarith only [H.bounded_integral hV,h]

end PairEstimate

end Radial

end PMix.Fixed
