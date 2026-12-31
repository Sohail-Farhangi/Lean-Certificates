module

public import PCoeff.HingeSteady

/-! # Undoing a constant change of defect threshold -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


theorem undo_scale (k : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {g : ℝ → ℝ} (h : ∀ᶠ u in 𝓝[>] (0:ℝ), c * scale k u ≤ g (C*u)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), d ≤ g u / scale k u := by
  have hi := inv_pos.mpr hC
  have hp := pow_pos hi (k-1)
  refine ⟨c * (C⁻¹^(k-1) / 2),by positivity,?_⟩
  filter_upwards [(Return.dilate hi).eventually h,unit_small,
    (Return.regular_scale k hi).eventually (lt_mem_nhds (half_lt_self hp))] with u hh hu ht
  rw [mul_inv_cancel_left₀ hC.ne'] at hh
  calc
    _ ≤ c * (scale k (C⁻¹*u) / scale k u) := mul_le_mul_of_nonneg_left (le_of_lt ht) hc.le
    _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hh (scale_pos k hu).le

end Hinge

end Prism
end PMix.Fixed
