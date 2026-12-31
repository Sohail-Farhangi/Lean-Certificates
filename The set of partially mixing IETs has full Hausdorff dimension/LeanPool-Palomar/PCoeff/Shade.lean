module

public import PCoeff.PowerCap

/-! # Variable truncation by a second linear functional -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable (Z : Space k →ₗ[ℝ] ℝ) {x : Space k}


def shade (S : Set (Space k)) (Z : Space k →ₗ[ℝ] ℝ) :=
  {x | dir L x ∈ S ∧ 0 < L x ∧ Z x ≤ 1}

theorem shade_meas (h : MeasurableSet S) : MeasurableSet (shade L S Z) :=
  (h.preimage (dir_meas L)).inter
    ((measurableSet_Ioi.preimage L.continuous_of_finiteDimensional.measurable).inter
      (measurableSet_Iic.preimage Z.continuous_of_finiteDimensional.measurable))

def under (Z : Space k →ₗ[ℝ] ℝ) := {p : Space k × ℝ | p.2 ≤ ((Z p.1)⁻¹)^k}

theorem under_meas : MeasurableSet (under Z) :=
  measurableSet_le measurable_snd
    ((Z.continuous_of_finiteDimensional.measurable.comp measurable_fst).inv.pow_const k)

theorem z_identity (h : L x ≠ 0) : L x * Z (dir L x) = Z x := by
  rw [← smul_eq_mul,← map_smul,dir_restore L h]

theorem slice_iff (hk : k ≠ 0) (h : 0 < L x) (hz : 0 < Z (dir L x)) :
    Z x ≤ 1 ↔ power L x ≤ ((Z (dir L x))⁻¹)^k := by
  change Z x ≤ 1 ↔ (L x)^k ≤ ((Z (dir L x))⁻¹)^k
  rw [pow_le_pow_iff_left₀ h.le (inv_pos.mpr hz).le hk,← one_div,le_div_iff₀ hz,
    z_identity L Z h.ne']

end Sector
end PMix.Fixed
