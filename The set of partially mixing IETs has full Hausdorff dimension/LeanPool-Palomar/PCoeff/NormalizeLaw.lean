module

public import PCoeff.MassRange

/-! # Normalizing a finite measure of positive real mass -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Sector
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

def law (μ : Measure Z) := (μ Set.univ)⁻¹ • μ

theorem law_prob (hp : 0 < μ.real Set.univ) : IsProbabilityMeasure (law μ) := by
  rw [measureReal_def,ENNReal.toReal_pos_iff] at hp
  refine ⟨?_⟩
  rw [law,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne]

theorem law_real (E : Set Z) : (law μ).real E = μ.real E / μ.real Set.univ := by
  rw [measureReal_def,law,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    mul_comm,div_eq_mul_inv]
  rfl

end Sector
end PMix.Fixed
