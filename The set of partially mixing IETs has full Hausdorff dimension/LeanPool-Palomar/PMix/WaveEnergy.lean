module

public import PMix.WavePoly

/-! # Energy of the difference average away from zero frequency -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open scoped ComplexConjugate Topology
open PMix.Sampling Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))


theorem wave_energy (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (g : H) :
    ‖shiftWave U s c a g‖^2 =
      ∫ t, ‖ray s c t‖^2 * ‖phase t - 1‖^2 ∂law U g := by
  have hm : Continuous (fun t ↦ ‖ray s c t‖^2 * ‖phase t - 1‖^2) := by
    have ht := ray_cont s c
    unfold phase
    fun_prop
  rw [← wave_calc,multiplier_energy,law,integral_map (turn_meas _).aemeasurable
    hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun z ↦ by
    simp only [wave_value,norm_mul,norm_phase,one_mul,RCLike.norm_conj,mul_pow])

theorem energy_le (s : Finset ℤ) (c : ℤ → ℝ) (a : ℤ) (g : H)
    (hb : ∀ t, ‖ray s c t‖ ≤ 1) :
    ‖shiftWave U s c a g‖^2 ≤
      4 * ∫ t, ‖ray s c t‖ ∂(law U g).restrict (Set.Ioo 0 1) := by
  let E := Set.Ioo (0:ℝ) 1
  have hi : Integrable (fun t ↦ ‖ray s c t‖) (law U g) :=
    (Integrable.of_bound (ray_cont s c).aestronglyMeasurable 1 (.of_forall hb)).norm
  have ha : Integrable (E.indicator (fun t ↦ 4 * ‖ray s c t‖)) (law U g) :=
    (hi.const_mul _).indicator measurableSet_Ioo
  rw [wave_energy,← integral_const_mul,← integral_indicator measurableSet_Ioo]
  refine le_trans (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge)
    (norm_integral_le_of_norm_le ha ?_)
  filter_upwards [law_ae U g] with t ht
  change t ∈ Set.Ico (0:ℝ) 1 at ht
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simp
  rw [Set.indicator_of_mem (show t ∈ E from ⟨he,ht.2⟩),Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hp : ‖phase t - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_phase,norm_one]; norm_num)
  have hu : ‖ray s c t‖^2 ≤ ‖ray s c t‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb t)
  exact (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) hp 2)
    (sq_nonneg _) (norm_nonneg _)).trans_eq (by ring)

end PMix.Motion
