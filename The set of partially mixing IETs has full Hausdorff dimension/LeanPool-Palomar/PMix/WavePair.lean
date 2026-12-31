module

public import PMix.WaveEnergy

/-! # Spectral control of a real weighted sum of correlations -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


def matrixEntry (v g : H) (a : ℤ) : ℂ :=
  ⟪v,U (signed a) (U (step 1) g - g)⟫_ℂ

theorem wave_cauchy (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (v g : H)
    (hv : ‖v‖ ≤ 1) (hb : ∀ t, ‖ray s c t‖ ≤ 1) :
    ‖∑ d ∈ s, (c d : ℂ) * matrixEntry U v g (a+d)‖^2 ≤
      4 * ∫ t, ‖ray s c t‖ ∂(law U g).restrict (Set.Ioo 0 1) := by
  have he : (∑ d ∈ s, (c d : ℂ) * matrixEntry U v g (a+d)) = ⟪v,shiftWave U s c a g⟫_ℂ := by
    simp only [matrixEntry,shiftWave,inner_sum,inner_smul_right]
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hv)) 2).trans (energy_le U s c a g hb)

end PMix.Motion
