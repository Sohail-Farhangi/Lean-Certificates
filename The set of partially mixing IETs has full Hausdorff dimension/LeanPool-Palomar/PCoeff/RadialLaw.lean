module

public import PCoeff.PowerCap

/-! # Finite-sector radial marginal by testing initial intervals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}


def bar (b : ℝ) := volume.restrict (Set.Ioc (0:ℝ) b)

instance (b : ℝ) : IsFiniteMeasure (bar b) := by
  constructor
  rw [bar,Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

theorem radial_law (hS : volume (cut L S 1) ≠ ∞) (hB : 0 < B) (hk : k ≠ 0) :
    (volume.restrict (cut L S B)).map (power L) =
      volume (cut L S 1) • bar (B^k) := by
  let _ := cut_finite L hS hB
  apply Measure.ext_of_Iic
  intro q
  have he : Set.Iic q ∩ Set.Ioc (0:ℝ) (B^k) = Set.Ioc 0 (min q (B^k)) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc,le_min_iff]
    tauto
  rw [Measure.map_apply (power_meas L) measurableSet_Iic,Measure.restrict_apply
    (measurableSet_Iic.preimage (power_meas L)),cap_vol L S hB q hk,Measure.smul_apply,
    bar,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Ioc,sub_zero]
  rfl

def polar (x : Space k) : Space k × ℝ := (dir L x,power L x)

theorem polar_meas : Measurable (polar L) := (dir_meas L).prodMk (power_meas L)

end Sector
end PMix.Fixed
