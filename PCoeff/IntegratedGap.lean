module

public import PCoeff.SubsetGap

/-! # Integrating a relative deviation estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Rare
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
  {f g : Z → ℝ} {b a : ℝ} {V : Set Z}


omit [IsFiniteMeasure ν] in
theorem integrated_gap (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ᵐ z ∂ν, |f z - a*g z| ≤ b*g z) :
    |(∫ z, f z ∂ν) - a * (∫ z, g z ∂ν)| ≤ b * (∫ z, g z ∂ν) := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub hf (hg.const_mul _)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hf.sub (hg.const_mul _)).abs (hg.const_mul _) h)

end Sector
end PMix.Fixed
