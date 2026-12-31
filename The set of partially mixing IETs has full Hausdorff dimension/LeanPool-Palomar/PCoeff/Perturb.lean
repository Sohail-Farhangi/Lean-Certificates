module

public import PCoeff.DotTest

/-! # A point witness controls a product of two shrinking tiles -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


theorem perturb {z' : Space k} (hH : ∀ i j, |H i j| ≤ R) (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ 1) (hz : ‖z'‖ ≤ 1) :
    |y ⬝ᵥ (H *ᵥ x)| ≤ |z' ⬝ᵥ (H *ᵥ z)| + k^2 * R * (‖x-z‖ + ‖y-z'‖) := by
  have e : y ⬝ᵥ (H *ᵥ x) =
      z' ⬝ᵥ (H *ᵥ z) + (z' ⬝ᵥ (H *ᵥ (x-z)) + (y-z') ⬝ᵥ (H *ᵥ x)) := by
    rw [mulVec_sub,dotProduct_sub,sub_dotProduct]
    abel
  rw [e,mul_add]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · exact (test_bound hH _ _).trans (mul_le_of_le_one_right (by positivity) hz)
  exact (test_bound hH _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hx) (norm_nonneg _))

end Return

end PMix.Fixed
