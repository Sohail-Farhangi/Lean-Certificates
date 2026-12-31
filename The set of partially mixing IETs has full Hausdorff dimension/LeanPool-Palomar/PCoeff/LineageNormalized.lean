module

public import PCoeff.LineageRay

/-! # Actual heights evolve by the same dual recursion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


variable (reg : Fit D δ U.initialHeight ω)
include reg

theorem r_position (b : ℕ) :
    (∀ i, 0 < U.rAt ω b i) ∧ total (U.rAt ω b) = 1 := by
  have ht : 0 < U.scaleAt ω b := (reg.at_height b).pos
  constructor
  · intro i
    change 0 < (U.scaleAt ω b)⁻¹ * U.roofAt ω b i
    exact mul_pos (inv_pos.mpr ht) ((mul_pos reg.rich.pos ht).trans_le
      ((reg.at_height b).spread i))
  rw [rAt,unitHeight,total_smul]
  exact inv_mul_cancel₀ ht.ne'

theorem r_pass (b : ℕ) :
    U.rAt ω (b+1) = ray (U.mat (ω b)) (U.rAt ω b) := by
  have he := (U.cell_link ω reg b).2.1
  change U.rAt ω (b+1) = U.shrinkAt ω b 1 • (U.rAt ω b ᵥ* U.mat (ω b)) at he
  have ht := (U.r_position reg (b+1)).2
  rw [he,total_smul] at ht
  rw [he,ray_eq,(eq_inv_of_mul_eq_one_left ht)]

end Atlas

end PMix.Lineage
