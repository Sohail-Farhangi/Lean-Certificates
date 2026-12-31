module

public import PCoeff.Across
public import PCoeff.Kernel

/-! # Area distortion at the future end of a split return -/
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

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}

open Sector
variable {U V : Set (Space k)}

open Rare
variable {b : ℝ} {w : Block r A J n}


def inletLaw (r : Rows (Fin k)) (A : List (Arrow (Fin k))) :=
  rays (total r) (inlet r A)

theorem area_lip (h : y ∈ baseSet r) (x z : Space k) :
    |pairing (row r) x y - pairing (row r) z y| ≤ ‖x-z‖ := by
  change |height r y ⬝ᵥ x - height r y ⬝ᵥ z| ≤ _
  rw [← dotProduct_sub,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, height r y i * ‖x-z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (height_nn h.1 i),← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-z) i) (height_nn h.1 i)
    _ = _ := by rw [← Finset.sum_mul,← total_eq,h.2,one_mul]

include C hs in
theorem inlet_floor (hx : x ∈ slice J) :
    ∀ᵐ y ∂inletLaw r A, 1 ≤ Sector.weight (row r) x y := by
  filter_upwards [rays_ae _ (inlet_patch C hs).meas] with y hy
  have he := area_range C hs hx.2 (inlet_source hy)
  have hp := (C.pos_inv A).1.trans_le he.1
  exact (one_le_inv₀ (pow_pos hp k)).mpr (pow_le_one₀ hp.le he.2)

end Return

end PMix.Fixed
